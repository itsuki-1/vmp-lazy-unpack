use std::collections::HashMap;
use std::fs;
use std::path::PathBuf;

use crate::api::bit32::memory::with_memory;
use crate::arch::Arch;
use crate::catalog::{system_dll_dir, Catalog};
use crate::error::{error, Result};
use crate::guest::{read_ptr, write_ptr};
use crate::imports::{ImportKey, SlotMap};
use crate::pe::Pe;
use crate::tracer::{heap_allocate, load_emu_module, Engine};
use crate::windows::constants::{MEM_COMMIT, MEM_RESERVE, PAGE_EXECUTE_READWRITE};
use crate::windows::{
    collect_imports, entry_point, export_key, initialize_tls, ExportKey, PAGE_SIZE,
};

/// The C and C++ runtimes of Microsoft. A program calls them for everything,
/// but what they need themselves is modelled, so their own code can run.
const LIBRARIES: [&str; 17] = [
    "ucrtbase.dll",
    "vcruntime140.dll",
    "vcruntime140_1.dll",
    "vcruntime140_threads.dll",
    "msvcp140.dll",
    "msvcp140_1.dll",
    "msvcp140_2.dll",
    "msvcp140_atomic_wait.dll",
    "concrt140.dll",
    "msvcrt.dll",
    "msvcr100.dll",
    "msvcp100.dll",
    "msvcr110.dll",
    "msvcp110.dll",
    "msvcr120.dll",
    "msvcp120.dll",
    "msvcr90.dll",
];

struct Library {
    exports: HashMap<ExportKey, u64>,
}

#[derive(Default)]
struct Libraries {
    loaded: HashMap<String, Library>,
    /// Base and entry point of each, in the order they have to start.
    starts: Vec<(u64, u64)>,
    tls_count: u64,
}

fn reserve(uc: &mut Engine, size: u64) -> Result<u64> {
    let arch = uc.data().arch;
    let flags = MEM_COMMIT | MEM_RESERVE;
    let (base, length) = with_memory(uc, |memory, uc| {
        memory.allocate(uc, arch, 0, size, 0, flags, PAGE_EXECUTE_READWRITE)
    })
    .map_err(|_| error("no memory for a runtime library"))?;
    uc.data_mut().unpack.followed.push((base, base + length));
    return Ok(base);
}

/// The library next to the input or the one of this system. Without either,
/// as on another system, the calls stay with the model.
fn find_library(catalog: &Catalog, arch: &Arch, name: &str) -> Option<Pe> {
    if !LIBRARIES.contains(&name) {
        return None;
    }
    let path = if catalog.is_local_module(name) {
        PathBuf::from(catalog.module_path(name))
    } else {
        system_dll_dir(arch).ok()?.join(name)
    };
    let pe = Pe::parse(fs::read(path).ok()?).ok()?;
    return (pe.machine == arch.machine).then_some(pe);
}

impl Libraries {
    /// Maps the library behind `module` unless it is there already. Returns
    /// its name, or nothing when it is not one that runs itself.
    fn load(&mut self, uc: &mut Engine, module: &str) -> Result<Option<String>> {
        let (arch, catalog) = (uc.data().arch, uc.data().catalog.clone());
        let name = catalog.api_set_host(module).unwrap_or(module).to_string();
        if self.loaded.contains_key(&name) {
            return Ok(Some(name));
        }
        let Some(pe) = find_library(&catalog, arch, &name) else {
            return Ok(None);
        };
        let base = reserve(uc, pe.image_size())?;
        let pe = pe.rebased(base)?;
        uc.mem_write(base, &pe.mapped_image())?;
        let mut exports = HashMap::new();
        for export in pe.exports()?.into_iter().filter(|export| !export.forwarded) {
            let address = base + u64::from(export.address);
            exports.insert(ExportKey::Ordinal(export.ordinal), address);
            if let Some(name) = export.name {
                exports.insert(ExportKey::Name(name), address);
            }
        }
        self.loaded.insert(name.clone(), Library { exports });
        for (slot, key) in collect_imports(&pe)?.iter() {
            let address = self.address_of(uc, key)?;
            write_ptr(uc, arch, slot, address.unwrap_or(0))?;
        }
        if initialize_tls(uc, &pe, self.tls_count, heap_allocate)? {
            self.tls_count += 1;
        }
        if pe.optional_header.address_of_entry_point != 0 {
            self.starts.push((base, entry_point(&pe)));
        }
        return Ok(Some(name));
    }

    fn address_of(&mut self, uc: &mut Engine, (module, symbol): &ImportKey) -> Result<Option<u64>> {
        let key = export_key(symbol);
        if let Some(name) = self.load(uc, module)? {
            return Ok(self.loaded[&name].exports.get(&key).copied());
        }
        if !uc.data().process.module_bases.contains_key(module) {
            load_emu_module(uc, module)?;
        }
        let process = &uc.data().process;
        let base = process.module_bases.get(module).copied();
        return Ok(base.and_then(|base| process.export_lookup.get(&(base, key)).copied()));
    }

    /// Code that tells every library that the process starts, as the loader
    /// of Windows does, and goes on to `entry` with what that was given.
    fn start_code(&self, arch: &Arch, entry: u64) -> Vec<u8> {
        let mut code = Vec::new();
        if arch.bits == 32 {
            for (base, start) in &self.starts {
                code.extend([0x6A, 0x01, 0x6A, 0x01]); // push 1; push 1
                code.push(0x68); // push base
                code.extend((*base as u32).to_le_bytes());
                code.push(0xB8); // mov eax, start
                code.extend((*start as u32).to_le_bytes());
                code.extend([0xFF, 0xD0]); // call eax
            }
            code.push(0xB8); // mov eax, entry
            code.extend((entry as u32).to_le_bytes());
            code.extend([0xFF, 0xE0]); // jmp eax
            return code;
        }
        code.extend([0x51, 0x52, 0x41, 0x50]); // push rcx; push rdx; push r8
        code.extend([0x48, 0x83, 0xEC, 0x20]); // sub rsp, 20h
        for (base, start) in &self.starts {
            code.extend([0x48, 0xB9]); // mov rcx, base
            code.extend(base.to_le_bytes());
            code.extend([0xBA, 0x01, 0x00, 0x00, 0x00]); // mov edx, 1
            code.extend([0x41, 0xB8, 0x01, 0x00, 0x00, 0x00]); // mov r8d, 1
            code.extend([0x48, 0xB8]); // mov rax, start
            code.extend(start.to_le_bytes());
            code.extend([0xFF, 0xD0]); // call rax
        }
        code.extend([0x48, 0x83, 0xC4, 0x20]); // add rsp, 20h
        code.extend([0x41, 0x58, 0x5A, 0x59]); // pop r8; pop rdx; pop rcx
        code.extend([0x48, 0xB8]); // mov rax, entry
        code.extend(entry.to_le_bytes());
        code.extend([0xFF, 0xE0]); // jmp rax
        return code;
    }
}

/// Connects a loader to the real runtime libraries it is linked with. They
/// are copies of its own: whoever asks for the modules by name, like the
/// payload does, gets the ones of the model, whose functions have the names
/// the imports of the output need.
///
/// Returns where to start instead of `entry`.
pub fn connect(uc: &mut Engine, slots: &SlotMap<ImportKey>, entry: u64) -> Result<u64> {
    const TEB_TLS_VECTOR: u64 = 11;
    let arch = uc.data().arch;
    let tls_vector = read_ptr(uc, arch, arch.teb_base + TEB_TLS_VECTOR * arch.ptr)?;
    let mut libraries = Libraries {
        tls_count: u64::from(tls_vector != 0),
        ..Libraries::default()
    };
    for (slot, (module, symbol)) in slots.iter() {
        let Some(name) = libraries.load(uc, module)? else {
            continue;
        };
        let export = libraries.loaded[&name].exports.get(&export_key(symbol));
        if let Some(address) = export {
            write_ptr(uc, arch, slot, *address)?;
        }
    }
    if libraries.starts.is_empty() {
        return Ok(entry);
    }
    let code = libraries.start_code(arch, entry);
    let address = reserve(uc, (code.len() as u64).max(PAGE_SIZE))?;
    uc.mem_write(address, &code)?;
    return Ok(address);
}

#[cfg(all(test, windows))]
mod tests {
    use std::path::Path;

    use object::pe::SectionFlags;

    use super::*;
    use crate::arch::{BIT32, BIT64};
    use crate::binary::write_u32;
    use crate::run::run;
    use crate::testing::{options, Folder, PeBuilder};
    use crate::windows::testing::{exports, Image, Part};

    const CODE: SectionFlags = SectionFlags(0x6000_0020);

    /// A program that returns what `function` makes of the text "four".
    fn program(arch: &'static Arch, module: &str, function: &str) -> Vec<u8> {
        // The code comes first, so the place of the import is found by
        // building the file twice.
        let mut slot = 0;
        for _ in 0..2 {
            let mut builder = PeBuilder::new(arch);
            let base = 0x40_0000u32;
            let mut code = Vec::new();
            if arch.bits == 64 {
                code.extend([0x48, 0x83, 0xEC, 0x28]); // sub rsp, 28h
                code.extend([0x48, 0x8D, 0x0D, 0x0B, 0x00, 0x00, 0x00]); // lea rcx, [text]
                code.extend([0xFF, 0x15]); // call [slot]
                code.extend((slot as u32).wrapping_sub(0x1000 + 17).to_le_bytes());
                code.extend([0x48, 0x83, 0xC4, 0x28, 0xC3]); // add rsp, 28h; ret
            } else {
                code.push(0x68); // push text
                code.extend((base + 0x1000 + 13).to_le_bytes());
                code.extend([0xFF, 0x15]); // call [slot]
                code.extend((base + slot as u32).to_le_bytes());
                code.extend([0x59, 0xC3]); // pop ecx; ret
            }
            code.extend(b"four\0");
            builder.image_base = base.into();
            builder.entry_rva = builder.section(".text", CODE, &code);
            builder.imports(true, &[(module, &[function])]);
            let file = builder.build();
            let pe = Pe::parse(file.clone()).unwrap();
            let found = pe.imports().unwrap()[0].imports[0].rva;
            if std::mem::replace(&mut slot, found) == found {
                return file;
            }
        }
        unreachable!("the import moved");
    }

    /// A library whose `strlen` returns 7.
    fn library(arch: &'static Arch) -> Vec<u8> {
        const RVA: u32 = 0x1000;
        let (mut data, directory) = exports(RVA, &["strlen"]);
        let code = data.len() - 8;
        data[code..].copy_from_slice(&[0xB8, 7, 0, 0, 0, 0xC3, 0xCC, 0xCC]); // mov eax, 7; ret
        write_u32(&mut data, 40, u64::from(RVA) + code as u64).unwrap();
        let image = Image {
            arch,
            base: 0x1000_0000,
            entry: 0,
            dll: true,
            parts: vec![Part::code(".text", data)],
            directories: vec![directory],
        };
        return image.build();
    }

    /// What ends a program that returns the result of `strlen`. The content of
    /// `beside` is next to it under the name of the library.
    fn end_of_program(arch: &'static Arch, module: &str, beside: Option<&[u8]>) -> String {
        let kind = if beside.is_some() { "own" } else { "system" };
        let folder = Folder::new(&format!("runtime-{}-{}-{}", kind, arch.bits, module));
        if let Some(library) = beside {
            fs::write(folder.join(module), library).unwrap();
        }
        let input = folder.join("program.exe");
        fs::write(&input, program(arch, module, "strlen")).unwrap();
        let result = run(&options(arch, &input, Path::new("unused.exe")));
        return result.err().unwrap().0;
    }

    #[test]
    fn a_program_runs_the_real_runtime_of_this_system() {
        let modules = ["api-ms-win-crt-string-l1-1-0.dll", "msvcrt.dll"];
        for (arch, module) in [&BIT64, &BIT32].into_iter().zip(modules) {
            let message = end_of_program(arch, module, None);
            assert!(message.ends_with("exit code 0x4"), "{} {}", module, message);
        }
    }

    #[test]
    fn a_runtime_beside_the_program_is_used() {
        for arch in [&BIT64, &BIT32] {
            let library = library(arch);
            for (module, expected) in [
                ("msvcr120.dll", "exit code 0x7"),
                // Windows takes these from its own folder in any case.
                ("msvcrt.dll", "exit code 0x4"),
                ("ucrtbase.dll", "exit code 0x4"),
            ] {
                let message = end_of_program(arch, module, Some(&library));
                assert!(message.ends_with(expected), "{} {}", module, message);
            }
        }
    }

    #[test]
    fn the_runtimes_of_older_compilers_start() {
        for arch in [&BIT64, &BIT32] {
            // They come with programs and not with Windows.
            let folder = system_dll_dir(arch).unwrap();
            let modules = ["msvcr100.dll", "msvcr110.dll", "msvcr120.dll"];
            for module in modules.into_iter().filter(|module| folder.join(module).exists()) {
                let message = end_of_program(arch, module, None);
                assert!(message.ends_with("exit code 0x4"), "{} {}", module, message);
            }
        }
    }
}
