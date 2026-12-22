use std::fs;
use std::ops::Deref;
use std::path::{Path, PathBuf};
use std::rc::Rc;

use object::pe::{
    FileFlags, ImageDosHeader, ImageFileHeader, ImageImportDescriptor, Machine, SectionFlags,
    IMAGE_DIRECTORY_ENTRY_IMPORT, IMAGE_DOS_SIGNATURE, IMAGE_FILE_EXECUTABLE_IMAGE,
    IMAGE_NT_SIGNATURE, IMAGE_NUMBEROF_DIRECTORY_ENTRIES, IMAGE_SCN_CNT_CODE,
    IMAGE_SCN_CNT_INITIALIZED_DATA, IMAGE_SCN_MEM_EXECUTE, IMAGE_SCN_MEM_READ, IMAGE_SCN_MEM_WRITE,
};
use object::LittleEndian as LE;
use x86rc_emu::{Permission, Register};

use crate::api::{self, emulate_import, Call};
use crate::arch::Arch;
use crate::binary::write_u32;
use crate::catalog::{Catalog, ExportRecord};
use crate::guest::write_ptr;
use crate::imports::xor::keystream;
use crate::imports::Symbol;
use crate::pe::{
    headers_mut, pod_mut, with_optional, OptionalHeaderMut, Pe, IMPORT_DESCRIPTOR_SIZE,
};
use crate::run::Options;
use crate::tracer::{Engine, Tracer};
use crate::windows::{new_engine, round_up, synthetic_headers, PAGE_SIZE};

pub const DATA: SectionFlags =
    SectionFlags(IMAGE_SCN_CNT_INITIALIZED_DATA.0 | IMAGE_SCN_MEM_READ.0 | IMAGE_SCN_MEM_WRITE.0);
pub const CODE: SectionFlags =
    SectionFlags(IMAGE_SCN_CNT_CODE.0 | IMAGE_SCN_MEM_EXECUTE.0 | IMAGE_SCN_MEM_READ.0);

const PE_OFFSET: usize = 0x80;
const HEADER_SIZE: usize = 0x400;
const FILE_ALIGNMENT: usize = 0x200;

/// A folder for the files of one test, which goes when the test ends. Another
/// run of the tests at the same time has its own.
pub struct Folder(PathBuf);

impl Folder {
    pub fn new(name: &str) -> Folder {
        let name = format!("vmp-unpack-{}-{}", std::process::id(), name);
        let path = std::env::temp_dir().join(name);
        fs::create_dir_all(&path).unwrap();
        return Folder(path);
    }
}

impl Deref for Folder {
    type Target = Path;

    fn deref(&self) -> &Path {
        return &self.0;
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// What the program does when it is given nothing but the two files.
pub fn options<'a>(arch: &'static Arch, input: &'a Path, output: &'a Path) -> Options<'a> {
    return Options {
        input,
        output,
        trace: None,
        project_root: Path::new(env!("CARGO_MANIFEST_DIR")),
        arch,
        single_step: false,
        imports_only: false,
        keep_entry: false,
    };
}

/// A process with a stack and a heap, but without an image or modules.
pub fn engine(arch: &'static Arch) -> Engine {
    let catalog = Rc::new(Catalog::empty(arch));
    let mut uc = new_engine(arch, Tracer::new(arch, catalog, None));
    uc.mem_map(arch.stack_base, arch.stack_size, Permission::ALL)
        .unwrap();
    uc.mem_map(arch.emu_heap_base, arch.emu_heap_size, Permission::ALL)
        .unwrap();
    uc.reg_write(arch.sp, arch.stack_base + arch.stack_size / 2)
        .unwrap();
    return uc;
}

/// Calls a modelled function with the arguments where a guest puts them.
/// Returns nothing when the model declines the call.
pub fn call(uc: &mut Engine, name: &str, arguments: &[u64]) -> Option<u64> {
    let arch = uc.data().arch;
    let sp = uc.reg_read(arch.sp).unwrap();
    for (index, value) in arguments.iter().enumerate() {
        write_ptr(uc, arch, sp + arch.ptr * (index as u64 + 1), *value).unwrap();
    }
    if arch.bits == 64 {
        let registers = [Register::Rcx, Register::Rdx, Register::R8, Register::R9];
        for (register, value) in registers.into_iter().zip(arguments) {
            uc.reg_write(register, *value).unwrap();
        }
    }
    let handler = api::handler(&uc.data().platform, name);
    let entry = handler.unwrap_or_else(|| panic!("{} is not modelled", name));
    assert_eq!(entry.argument_count as usize, arguments.len(), "{}", name);
    let call = Call {
        arch,
        argument_base: None,
    };
    let reply = emulate_import(uc, handler, Some(Register::Rcx), call).unwrap();
    return reply.result.value();
}

/// Puts `data` into a new block of the guest heap.
pub fn place(uc: &mut Engine, data: &[u8]) -> u64 {
    let address = crate::tracer::heap_allocate(uc, data.len() as u64).unwrap();
    uc.mem_write(address, data).unwrap();
    return address;
}

/// A PE file with the given sections at 0x1000, 0x2000 and so on. One without
/// content is packed: it has a page of memory, but nothing in the file.
pub fn image(arch: &Arch, base: u64, entry: u32, sections: &[(&[u8], &[u8])]) -> Pe {
    const HEADERS: usize = 0x400;
    const CODE: u32 = 0x6000_0020;
    const DATA: u32 = 0xC000_0040;
    let pages = |content: &[u8]| content.len().max(1).next_multiple_of(0x1000);
    let size: usize = sections.iter().map(|(_, content)| pages(content)).sum();
    let mut data = vec![0u8; HEADERS];
    let count = sections.len() as u16;
    let space = (base, (0x1000 + size) as u64);
    let mut headers = synthetic_headers(&mut data, arch, count, 0x22, space).unwrap();
    with_optional!(&mut headers.optional, |optional| {
        optional.address_of_entry_point.set(LE, entry);
        optional.section_alignment.set(LE, 0x1000);
        optional.file_alignment.set(LE, 0x200);
    });
    let (mut address, mut contents) = (0x1000, Vec::new());
    for (header, (name, content)) in headers.sections.iter_mut().zip(sections) {
        let raw_size = content.len().next_multiple_of(0x200);
        header.name[..name.len()].copy_from_slice(name);
        header.virtual_size.set(LE, pages(content) as u32);
        header.virtual_address.set(LE, address);
        header.size_of_raw_data.set(LE, raw_size as u32);
        if raw_size != 0 {
            let pointer = HEADERS + contents.len();
            header.pointer_to_raw_data.set(LE, pointer as u32);
        }
        let flags = if name.starts_with(b".text") || name.starts_with(b".vmp") {
            CODE
        } else {
            DATA
        };
        header.characteristics.set(LE, SectionFlags(flags));
        address += pages(content) as u32;
        contents.extend_from_slice(content);
        contents.resize(contents.len().next_multiple_of(0x200), 0);
    }
    data.extend(contents);
    return Pe::parse(data).unwrap();
}

/// An import by name, or by ordinal when written like `#12`.
pub fn symbol(text: &str) -> Symbol {
    return match text.strip_prefix('#') {
        Some(ordinal) => Symbol::Ordinal(ordinal.parse().unwrap()),
        None => Symbol::Name(text.to_string()),
    };
}

/// A catalog with these libraries, whose exports are numbered from one.
pub fn catalog(arch: &'static Arch, modules: &[(&str, &[&str])]) -> Catalog {
    let mut catalog = Catalog::empty(arch);
    for (module, names) in modules {
        let export = |(ordinal, name): (u64, &&str)| ExportRecord {
            name: Some(name.to_string()),
            ordinal,
            syscall: None,
        };
        let exports = (1..).zip(names.iter()).map(export).collect();
        catalog.modules.insert(module.to_string(), exports);
    }
    return catalog;
}

/// A text and the zero behind it, encrypted like the strings of the packer.
pub fn xor_text(key: u32, text: &str) -> Vec<u8> {
    return (0u32..)
        .zip(text.bytes().chain([0]))
        .map(|(index, byte)| byte ^ key.rotate_left(index).wrapping_add(index) as u8)
        .collect();
}

/// An encrypted import table for the address `rva` with the names it uses
/// behind it. A row is a symbol, the address of its slot and the slot's key.
pub fn xor_table(key: u32, rva: u64, module: &str, rows: &[(&str, u64, i32)]) -> Vec<u8> {
    let strings = rva + 4 * (2 + 3 * rows.len() as u64);
    let mut words = vec![strings as u32];
    let mut names = xor_text(key, module);
    for (name, slot, slot_key) in rows {
        let word = match symbol(name) {
            Symbol::Ordinal(ordinal) => 0x8000_0000 | u32::from(ordinal),
            Symbol::Name(name) => {
                let address = strings + names.len() as u64;
                names.extend(xor_text(key, &name));
                address as u32
            }
        };
        words.extend([word, *slot as u32, *slot_key as u32]);
    }
    words.push(0);
    let mut table: Vec<u8> = words.into_iter().flat_map(u32::to_le_bytes).collect();
    table.extend(names);
    return table;
}

/// The number in a text like `#10`.
fn number(text: &str) -> Option<u16> {
    return text.strip_prefix('#').and_then(|digits| digits.parse().ok());
}

/// An encrypted resource directory for the address `rva` with the data behind
/// it, laid out like the protector does. Resources are given with a type, a
/// name, a language and data, sorted the way a directory has to be.
pub fn hidden_resources(key: u32, rva: u64, resources: &[(&str, &str, u16, &[u8])]) -> Vec<u8> {
    type Names<'a> = Vec<(&'a str, Vec<(u16, &'a [u8])>)>;
    let mut types: Vec<(&str, Names)> = Vec::new();
    for &(kind, name, language, data) in resources {
        if types.last().is_none_or(|(last, _)| *last != kind) {
            types.push((kind, Vec::new()));
        }
        let names = &mut types.last_mut().unwrap().1;
        if names.last().is_none_or(|(last, _)| *last != name) {
            names.push((name, Vec::new()));
        }
        names.last_mut().unwrap().1.push((language, data));
    }
    // Addresses of the tables, one level after the other, then of the entries
    // for the data, the texts and the data.
    let size = |count: usize| 8 + 8 * count as u32;
    let mut next = size(types.len());
    let mut place = |size: u32| {
        next += size;
        return next - size;
    };
    let type_tables: Vec<u32> = types.iter().map(|(_, names)| place(size(names.len()))).collect();
    let name_tables: Vec<u32> = types
        .iter()
        .flat_map(|(_, names)| names)
        .map(|(_, languages)| place(size(languages.len())))
        .collect();
    let entries = place(16 * resources.len() as u32);
    let texts = place(0);

    let mut text_data: Vec<u8> = Vec::new();
    let mut id = |text: &str| match number(text) {
        Some(number) => u32::from(number),
        None => {
            let offset = texts + text_data.len() as u32;
            for (index, unit) in text.encode_utf16().chain([0]).enumerate() {
                text_data.extend((unit ^ keystream(key, index) as u16).to_le_bytes());
            }
            offset | 0x8000_0000
        }
    };
    let counts = |ids: &[&str]| {
        let numbers = ids.iter().filter(|text| number(text).is_some()).count() as u32;
        return [ids.len() as u32 - numbers, numbers];
    };
    let mut words: Vec<u32> = Vec::new();
    words.extend(counts(&types.iter().map(|(kind, _)| *kind).collect::<Vec<_>>()));
    for ((kind, _), table) in types.iter().zip(&type_tables) {
        words.extend([id(kind), table | 0x8000_0000]);
    }
    let mut tables = name_tables.iter();
    for (_, names) in &types {
        words.extend(counts(&names.iter().map(|(name, _)| *name).collect::<Vec<_>>()));
        for ((name, _), table) in names.iter().zip(&mut tables) {
            words.extend([id(name), table | 0x8000_0000]);
        }
    }
    let mut offsets = (entries..).step_by(16);
    for (_, languages) in types.iter().flat_map(|(_, names)| names) {
        words.extend([0, languages.len() as u32]);
        for ((language, _), offset) in languages.iter().zip(&mut offsets) {
            words.extend([u32::from(*language), offset]);
        }
    }
    let mut address = rva as u32 + texts + text_data.len() as u32;
    for (.., data) in resources {
        words.extend([address, data.len() as u32, 0, 0]);
        address += data.len() as u32;
    }
    let mut content: Vec<u8> = words
        .iter()
        .flat_map(|word| (word ^ key).to_le_bytes())
        .collect();
    content.extend(text_data);
    for (.., data) in resources {
        let bytes = data.iter().enumerate();
        content.extend(bytes.map(|(index, byte)| byte ^ keystream(key, index) as u8));
    }
    return content;
}

struct SectionDraft {
    name: [u8; 8],
    flags: SectionFlags,
    size: u64,
    content: Vec<u8>,
}

/// Puts a small PE file together. The sections follow each other in the file
/// and in memory in the order they are added.
pub struct PeBuilder {
    arch: &'static Arch,
    pub image_base: u64,
    pub entry_rva: u64,
    sections: Vec<SectionDraft>,
    directories: Vec<(usize, u64, u64)>,
}

impl PeBuilder {
    pub fn new(arch: &'static Arch) -> PeBuilder {
        return PeBuilder {
            arch,
            image_base: if arch.bits == 64 {
                0x1_4000_0000
            } else {
                0x40_0000
            },
            entry_rva: PAGE_SIZE,
            sections: Vec::new(),
            directories: Vec::new(),
        };
    }

    /// Address of the next section relative to the image.
    pub fn next_rva(&self) -> u64 {
        let sizes = self.sections.iter().map(|section| section.size);
        return PAGE_SIZE + sizes.map(|size| round_up(size, PAGE_SIZE)).sum::<u64>();
    }

    /// Adds a section and returns its address relative to the image.
    pub fn section(&mut self, name: &str, flags: SectionFlags, content: &[u8]) -> u64 {
        return self.packed_section(name, flags, content, content.len() as u64);
    }

    /// Adds a section that is larger in memory than in the file.
    pub fn packed_section(
        &mut self,
        name: &str,
        flags: SectionFlags,
        content: &[u8],
        size: u64,
    ) -> u64 {
        let rva = self.next_rva();
        let mut padded = [0u8; 8];
        padded[..name.len()].copy_from_slice(name.as_bytes());
        self.sections.push(SectionDraft {
            name: padded,
            flags,
            size,
            content: content.to_vec(),
        });
        return rva;
    }

    pub fn directory(&mut self, index: usize, rva: u64, size: u64) {
        self.directories.push((index, rva, size));
    }

    /// Adds a section with an import directory. Symbols are written like in
    /// [`symbol`]. Without `lookups` the address tables hold the only names,
    /// as some linkers leave it.
    pub fn imports(&mut self, lookups: bool, modules: &[(&str, &[&str])]) -> u64 {
        let content = import_table(self.arch, self.next_rva(), lookups, modules);
        let rva = self.section(".idata", DATA, &content);
        let size = (modules.len() as u64 + 1) * IMPORT_DESCRIPTOR_SIZE;
        self.directory(IMAGE_DIRECTORY_ENTRY_IMPORT, rva, size);
        return rva;
    }

    pub fn build(&self) -> Vec<u8> {
        let arch = self.arch;
        let mut data = vec![0u8; HEADER_SIZE];
        let mut pointers = Vec::new();
        for section in &self.sections {
            pointers.push(data.len() as u32);
            data.extend_from_slice(&section.content);
            data.resize(data.len().next_multiple_of(FILE_ALIGNMENT), 0);
        }
        let dos = pod_mut::<ImageDosHeader>(&mut data, 0).unwrap();
        dos.e_magic.set(LE, IMAGE_DOS_SIGNATURE);
        dos.e_lfanew.set(LE, PE_OFFSET as u32);
        write_u32(&mut data, PE_OFFSET, u64::from(IMAGE_NT_SIGNATURE)).unwrap();
        let file = pod_mut::<ImageFileHeader>(&mut data, PE_OFFSET + 4).unwrap();
        file.machine.set(LE, Machine(arch.machine));
        file.number_of_sections.set(LE, self.sections.len() as u16);
        file.size_of_optional_header.set(LE, arch.optional_size);
        file.characteristics
            .set(LE, FileFlags(IMAGE_FILE_EXECUTABLE_IMAGE.0));
        let mut headers = headers_mut(&mut data).unwrap();
        with_optional!(&mut headers.optional, |optional| {
            optional.magic.set(LE, arch.magic);
            optional
                .address_of_entry_point
                .set(LE, self.entry_rva as u32);
            optional.section_alignment.set(LE, PAGE_SIZE as u32);
            optional.file_alignment.set(LE, FILE_ALIGNMENT as u32);
            optional.size_of_image.set(LE, self.next_rva() as u32);
            optional.size_of_headers.set(LE, HEADER_SIZE as u32);
            optional
                .number_of_rva_and_sizes
                .set(LE, IMAGE_NUMBEROF_DIRECTORY_ENTRIES as u32);
        });
        match &mut headers.optional {
            OptionalHeaderMut::Bit32(optional) => {
                optional.image_base.set(LE, self.image_base as u32)
            }
            OptionalHeaderMut::Bit64(optional) => optional.image_base.set(LE, self.image_base),
        }
        for &(index, rva, size) in &self.directories {
            headers.directories[index]
                .virtual_address
                .set(LE, rva as u32);
            headers.directories[index].size.set(LE, size as u32);
        }
        let mut rva = PAGE_SIZE;
        for ((section, header), pointer) in self.sections.iter().zip(headers.sections).zip(pointers)
        {
            header.name = section.name;
            header.virtual_size.set(LE, section.size as u32);
            header.virtual_address.set(LE, rva as u32);
            header.characteristics.set(LE, section.flags);
            rva += round_up(section.size, PAGE_SIZE);
            if !section.content.is_empty() {
                let raw_size = section.content.len().next_multiple_of(FILE_ALIGNMENT);
                header.size_of_raw_data.set(LE, raw_size as u32);
                header.pointer_to_raw_data.set(LE, pointer);
            }
        }
        return data;
    }
}

fn import_table(arch: &Arch, rva: u64, lookups: bool, modules: &[(&str, &[&str])]) -> Vec<u8> {
    let mut content = vec![0u8; (modules.len() + 1) * IMPORT_DESCRIPTOR_SIZE as usize];
    for (index, (module, symbols)) in modules.iter().enumerate() {
        let name = rva + content.len() as u64;
        content.extend_from_slice(module.as_bytes());
        content.push(0);
        let mut thunks = Vec::new();
        for text in *symbols {
            thunks.push(match symbol(text) {
                Symbol::Ordinal(ordinal) => arch.ordinal_flag | u64::from(ordinal),
                Symbol::Name(name) => {
                    let hint = rva + content.len() as u64;
                    content.extend_from_slice(&[0, 0]);
                    content.extend_from_slice(name.as_bytes());
                    content.push(0);
                    hint
                }
            });
        }
        thunks.push(0);
        content.resize(content.len().next_multiple_of(arch.ptr_len()), 0);
        let table: Vec<u8> = thunks
            .iter()
            .flat_map(|thunk| thunk.to_le_bytes()[..arch.ptr_len()].to_vec())
            .collect();
        let first = rva + content.len() as u64;
        content.extend_from_slice(&table);
        let original = if lookups {
            content.extend_from_slice(&table);
            first + table.len() as u64
        } else {
            0
        };
        let offset = index * IMPORT_DESCRIPTOR_SIZE as usize;
        let descriptor = pod_mut::<ImageImportDescriptor>(&mut content, offset).unwrap();
        descriptor.original_first_thunk.set(LE, original as u32);
        descriptor.name.set(LE, name as u32);
        descriptor.first_thunk.set(LE, first as u32);
    }
    return content;
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arch::{BIT32, BIT64};
    use crate::imports::import_slots;
    use crate::pe::Pe;

    #[test]
    fn built_files_are_read_back() {
        for arch in [&BIT64, &BIT32] {
            for lookups in [true, false] {
                let mut builder = PeBuilder::new(arch);
                assert_eq!(builder.packed_section("packed", DATA, &[], 0x2345), 0x1000);
                assert_eq!(builder.section("data", DATA, b"content"), 0x4000);
                builder.imports(
                    lookups,
                    &[("one.dll", &["First", "#7"]), ("two.dll", &["Last"])],
                );
                let pe = Pe::parse(builder.build()).unwrap();
                assert_eq!(pe.optional_header.image_base, builder.image_base);
                assert_eq!(pe.sections[0].size_of_raw_data, 0);
                assert_eq!(pe.bytes_at(0x4000, 7).unwrap(), b"content");
                let found: Vec<_> = import_slots(&pe)
                    .unwrap()
                    .iter()
                    .map(|(_, key)| format!("{}!{}", key.0, key.1))
                    .collect();
                assert_eq!(
                    found,
                    ["one.dll!First", "one.dll!ordinal_7", "two.dll!Last"]
                );
            }
        }
    }
}
