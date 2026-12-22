use std::collections::BTreeMap;

use object::pe::{SectionFlags, IMAGE_DIRECTORY_ENTRY_TLS, IMAGE_SUBSYSTEM_WINDOWS_CUI};
use object::LittleEndian as LE;
use x86rc_emu::{Engine, Permission, Register};

use crate::api::settings::WINDOWS_DIRECTORY;
use crate::api::startup::{command_line, environment_block, STANDARD_HANDLES, TICK_MULTIPLIER};
use crate::arch::{for_pe, Arch};
use crate::binary::{self, read_u32};
use crate::catalog::{Catalog, WindowsVersion};
use crate::error::{error, Result};
use crate::guest::{
    read_ptr, unicode_string_header, utf16_bytes, write_ptr, write_u32, write_uint,
};
use crate::pe::{align_up, with_optional, OptionalHeaderMut, Pe};
use crate::report::ModuleImage;
use crate::windows::constants::{PROCESS_ID, THREAD_ID};
use crate::windows::{
    basename, entry_point, map_bytes, map_emu_windows_modules, map_file_view, module_size,
    round_up, synthetic_headers, Environment, ModuleFormat, SetupInput, HOST_PATH,
    KUSER_SHARED_DATA_BASE, NTDLL, PAGE_SIZE,
};

const HOST_SIZE: u64 = 0x2000;
const FLAGS_RESERVED: u64 = 0x202;
const LOADER_ENTRY_OFFSET: u64 = 0x100;
const LOADER_ENTRY_SLOTS: u64 = 48;
const LOADER_FLAG_INITIALIZED: u64 = 1;
const LOADER_LISTS_OFFSET: u64 = 8;
const LOADER_BASE: u64 = 6;
const LOADER_ENTRY_POINT: u64 = 7;
const LOADER_SIZE: u64 = 8;
const LOADER_FULL_NAME: u64 = 9;
const LOADER_BASE_NAME: u64 = 11;
const LOAD_LIST: u64 = 0;
const MEMORY_LIST: u64 = 1;
const INITIALIZATION_LIST: u64 = 2;
/// The modules every process starts with, in the order they are loaded in.
/// Kernel32 depends on kernelbase, which is therefore initialized before it.
const LOAD_ORDER: [&str; 3] = [NTDLL, "kernel32.dll", "kernelbase.dll"];
const INITIALIZATION_ORDER: [&str; 3] = [NTDLL, "kernelbase.dll", "kernel32.dll"];
const STACK_RESERVE: u64 = 0x1008;
const TEB_STACK_BASE: u64 = 1;
const TEB_STACK_LIMIT: u64 = 2;
const TEB_SELF: u64 = 6;
const TEB_PROCESS_ID: u64 = 8;
const TEB_THREAD_ID: u64 = 9;
const TEB_TLS_VECTOR: u64 = 11;
const TEB_PEB: u64 = 12;
const PEB_IMAGE_BASE: u64 = 2;
const PEB_LOADER: u64 = 3;
const PEB_PARAMETERS: u64 = 4;
const PEB_HEAP: u64 = 6;
/// The only flag of a heap in a process nobody debugs.
const HEAP_GROWABLE: u64 = 2;
/// Where the pointers of the start parameters begin, and which they are.
const PARAMETERS_POINTERS: u64 = 0x10;
const PARAMETERS_HANDLES: u64 = 2;
const PARAMETERS_DIRECTORY: u64 = 5;
const PARAMETERS_IMAGE: u64 = 10;
const PARAMETERS_COMMAND_LINE: u64 = 12;
const PARAMETERS_ENVIRONMENT: u64 = 14;
/// The strings are given by address and not by offset.
const PARAMETERS_NORMALIZED: u64 = 1;
const TLS_DEFAULT_ALIGNMENT: u64 = 16;
const TLS_ALIGNMENT_SHIFT: u32 = 20;
const TLS_INVALID_ALIGNMENT: u32 = 15;

pub struct ProcessLayout {
    pub teb_size: u64,
    pub loader_length: u64,
    pub peb_processors: u64,
    pub heap_flags: u64,
    pub peb_version: u64,
    pub parameters_size: u64,
    pub environment_size: u64,
}

fn slot(arch: &Arch, base: u64, index: u64) -> u64 {
    return base + index * arch.ptr;
}

fn put_ptr<D>(uc: &mut Engine<D>, arch: &Arch, address: u64, value: u64) -> Result<()> {
    if value & !arch.mask != 0 {
        return Err(error("int too big to convert"));
    }
    return Ok(write_ptr(uc, arch, address, value)?);
}

fn map_process_host<D>(uc: &mut Engine<D>, arch: &Arch) -> Result<ModuleImage> {
    let mut host = vec![0u8; HOST_SIZE as usize];
    let mut headers =
        synthetic_headers(&mut host, arch, 1, 0x22, (arch.host_image_base, HOST_SIZE))?;
    with_optional!(&mut headers.optional, |optional| {
        optional.address_of_entry_point.set(LE, 0x1000);
        optional.base_of_code.set(LE, 0x1000);
        optional.size_of_code.set(LE, 0x200);
        optional.section_alignment.set(LE, 0x1000);
        optional.file_alignment.set(LE, 0x200);
        optional.size_of_headers.set(LE, 0x200);
        optional.subsystem.set(LE, IMAGE_SUBSYSTEM_WINDOWS_CUI);
    });
    if let OptionalHeaderMut::Bit32(optional) = &mut headers.optional {
        optional.base_of_data.set(LE, 0x1000);
    }
    let text = &mut headers.sections[0];
    text.name = *b".text\0\0\0";
    text.virtual_size.set(LE, 1);
    text.virtual_address.set(LE, 0x1000);
    text.size_of_raw_data.set(LE, 0x200);
    text.pointer_to_raw_data.set(LE, 0x200);
    text.characteristics.set(LE, SectionFlags(0x6000_0020));
    host[0x1000] = 0xCC;
    map_bytes(uc, arch.host_image_base, &host)?;
    return Ok(ModuleImage {
        name: "host.exe".to_string(),
        base: arch.host_image_base,
        size: host.len() as u32,
        entry: arch.return_sentinel,
        path: HOST_PATH.to_string(),
    });
}

/// The lists of loaded modules that the process environment block leads to. An
/// entry is followed by the path of its module, and that by the next entry.
#[derive(Clone, Copy, Default)]
pub struct LoaderData {
    next: u64,
}

impl LoaderData {
    fn map<D>(uc: &mut Engine<D>, arch: &Arch, length: u64) -> Result<LoaderData> {
        let base = arch.peb_ldr_base;
        uc.mem_map(base, arch.peb_ldr_size, Permission::ALL)?;
        write_u32(uc, base, length)?;
        write_u32(uc, base + 4, LOADER_FLAG_INITIALIZED)?;
        for list in [LOAD_LIST, MEMORY_LIST, INITIALIZATION_LIST] {
            let head = list_head(arch, list);
            write_ptr(uc, arch, head, head)?;
            write_ptr(uc, arch, head + arch.ptr, head)?;
        }
        return Ok(LoaderData {
            next: base + LOADER_ENTRY_OFFSET,
        });
    }

    /// Writes the entry of a module. Without space for one more, the module
    /// stays out of the lists, which only a guest that searches them can tell.
    fn write<D>(
        &mut self,
        uc: &mut Engine<D>,
        arch: &Arch,
        module: &ModuleImage,
    ) -> Result<Option<u64>> {
        let entry = self.next;
        let path = utf16_bytes(&module.path);
        let path_address = slot(arch, entry, LOADER_ENTRY_SLOTS);
        let path_length = path.len() as u64;
        let next = round_up(path_address + path_length + 2, 2 * arch.ptr);
        if next > arch.peb_ldr_base + arch.peb_ldr_size {
            return Ok(None);
        }
        self.next = next;
        uc.mem_write(path_address, &path)?;
        let name_length = utf16_bytes(basename(&module.path)).len() as u64;
        let name_address = path_address + path_length - name_length;
        for (descriptor, length, address) in [
            (LOADER_FULL_NAME, path_length, path_address),
            (LOADER_BASE_NAME, name_length, name_address),
        ] {
            let header = unicode_string_header(arch, length, address);
            uc.mem_write(slot(arch, entry, descriptor), &header)?;
        }
        put_ptr(uc, arch, slot(arch, entry, LOADER_BASE), module.base)?;
        let entry_point = slot(arch, entry, LOADER_ENTRY_POINT);
        put_ptr(uc, arch, entry_point, module.entry)?;
        write_u32(uc, slot(arch, entry, LOADER_SIZE), u64::from(module.size))?;
        return Ok(Some(entry));
    }

    /// Adds a module at the end of all lists, as for one that is loaded while
    /// the process runs.
    pub fn add<D>(
        &mut self,
        uc: &mut Engine<D>,
        arch: &Arch,
        module: &ModuleImage,
    ) -> Result<()> {
        if self.next == 0 {
            return Ok(());
        }
        if let Some(entry) = self.write(uc, arch, module)? {
            for list in [LOAD_LIST, MEMORY_LIST, INITIALIZATION_LIST] {
                append(uc, arch, list, entry)?;
            }
        }
        return Ok(());
    }
}

fn list_head(arch: &Arch, list: u64) -> u64 {
    return arch.peb_ldr_base + LOADER_LISTS_OFFSET + arch.ptr + slot(arch, 0, 2 * list);
}

fn append<D>(uc: &mut Engine<D>, arch: &Arch, list: u64, entry: u64) -> Result<()> {
    let head = list_head(arch, list);
    let node = slot(arch, entry, 2 * list);
    let last = read_ptr(uc, arch, head + arch.ptr)?;
    for (address, value) in [
        (node, head),
        (node + arch.ptr, last),
        (last, node),
        (head + arch.ptr, node),
    ] {
        write_ptr(uc, arch, address, value)?;
    }
    return Ok(());
}

/// A mapped system module as the loader knows it. An API set is not a module,
/// so what was mapped under its name goes by the name of its host.
pub fn system_module<D>(
    uc: &Engine<D>,
    catalog: &Catalog,
    name: &str,
    base: u64,
) -> Result<ModuleImage> {
    return Ok(ModuleImage {
        name: name.to_string(),
        base,
        size: module_size(uc, base)? as u32,
        entry: 0,
        path: catalog.module_path(name),
    });
}

/// Lists what is loaded when the process starts: the process image, the system
/// modules and the input if it is a library.
fn list_modules<D>(
    uc: &mut Engine<D>,
    arch: &Arch,
    length: u64,
    catalog: &Catalog,
    module_bases: &BTreeMap<String, u64>,
    (process_image, library): (&ModuleImage, Option<ModuleImage>),
) -> Result<LoaderData> {
    let position = |order: &[&str], module: &ModuleImage| {
        let found = order.iter().position(|known| *known == module.name);
        return found.unwrap_or(order.len());
    };
    let library_base = library.as_ref().map(|library| library.base);
    let mut modules: Vec<ModuleImage> = library.into_iter().collect();
    for (name, &base) in module_bases {
        modules.push(system_module(uc, catalog, name, base)?);
    }
    modules.sort_by_key(|module| {
        let is_api_set = catalog.api_set_host(&module.name).is_some();
        return (position(&LOAD_ORDER, module), is_api_set, module.base);
    });

    let mut loader = LoaderData::map(uc, arch, length)?;
    let mut entries = Vec::new();
    for module in std::iter::once(process_image).chain(&modules) {
        if let Some(entry) = loader.write(uc, arch, module)? {
            append(uc, arch, LOAD_LIST, entry)?;
            append(uc, arch, MEMORY_LIST, entry)?;
            entries.push((module, entry));
        }
    }
    // The process image has no initialization routine, and a library runs its
    // own after those of the modules it needs.
    entries.retain(|(module, _)| module.base != process_image.base);
    entries.sort_by_key(|(module, _)| {
        let is_library = library_base == Some(module.base);
        return (position(&INITIALIZATION_ORDER, module), is_library);
    });
    for (_, entry) in entries {
        append(uc, arch, INITIALIZATION_LIST, entry)?;
    }
    return Ok(loader);
}

/// Maps the parameters the process was started with behind the loader data.
/// They have to agree with what `GetCommandLine` and the like return.
fn map_process_parameters<D>(
    uc: &mut Engine<D>,
    arch: &Arch,
    layout: &ProcessLayout,
    path: &str,
) -> Result<u64> {
    let base = arch.peb_ldr_base + arch.peb_ldr_size;
    let field = |index: u64| slot(arch, PARAMETERS_POINTERS, index) as usize;
    let mut block = vec![0u8; layout.parameters_size as usize];
    let folder = &path[..path.len() - basename(path).len()];
    for (index, text) in [
        (PARAMETERS_DIRECTORY, folder),
        (PARAMETERS_IMAGE, path),
        (PARAMETERS_COMMAND_LINE, &command_line(path)),
    ] {
        let encoded = utf16_bytes(text);
        let address = base + block.len() as u64;
        let header = unicode_string_header(arch, encoded.len() as u64, address);
        block[field(index)..][..header.len()].copy_from_slice(&header);
        block.extend_from_slice(&encoded);
        block.extend_from_slice(&[0, 0]);
    }
    let environment = utf16_bytes(&format!("{}\0", environment_block()));
    let address = base + block.len() as u64;
    let size_field = layout.environment_size as usize;
    arch.write_ptr(&mut block, field(PARAMETERS_ENVIRONMENT), address)?;
    arch.write_ptr(&mut block, size_field, environment.len() as u64)?;
    block.extend_from_slice(&environment);
    for (index, (_, handle)) in STANDARD_HANDLES.iter().enumerate() {
        let position = field(PARAMETERS_HANDLES + index as u64);
        arch.write_ptr(&mut block, position, *handle)?;
    }
    let length = block.len() as u64;
    for (index, value) in [length, length, PARAMETERS_NORMALIZED].iter().enumerate() {
        binary::write_u32(&mut block, 4 * index, *value)?;
    }
    block.resize(round_up(length, PAGE_SIZE) as usize, 0);
    map_bytes(uc, base, &block)?;
    return Ok(base);
}

fn map_synthetic_process_state<D>(
    uc: &mut Engine<D>,
    arch: &Arch,
    layout: &ProcessLayout,
    process_image: Option<ModuleImage>,
    version: &WindowsVersion,
    prepare: impl FnOnce(&mut Engine<D>, u64) -> Result<()>,
) -> Result<(ModuleImage, u64)> {
    let (teb, peb) = (arch.teb_base, arch.peb_base);
    let build = u64::from(version.build);
    let (major, minor) = (u64::from(version.major), u64::from(version.minor));
    uc.mem_map(arch.stack_base, arch.stack_size, Permission::ALL)?;
    uc.mem_map(KUSER_SHARED_DATA_BASE, PAGE_SIZE, Permission::ALL)?;
    let hosted = process_image.is_none();
    let process_image = match process_image {
        Some(image) => image,
        None => map_process_host(uc, arch)?,
    };
    let host = process_image.base..process_image.base + u64::from(process_image.size);
    if !(hosted && host.contains(&arch.return_sentinel)) {
        uc.mem_map(arch.return_sentinel, PAGE_SIZE, Permission::ALL)?;
        uc.mem_write(arch.return_sentinel, &[0xCC])?;
    }
    uc.mem_map(arch.emu_heap_base, arch.emu_heap_size, Permission::ALL)?;
    uc.mem_map(teb, layout.teb_size, Permission::ALL)?;
    uc.mem_map(peb, PAGE_SIZE, Permission::ALL)?;
    let parameters = map_process_parameters(uc, arch, layout, &process_image.path)?;
    let stack_pointer = arch.stack_base + arch.stack_size - STACK_RESERVE;
    prepare(uc, stack_pointer)?;

    let os = peb + layout.peb_version;
    let kuser = KUSER_SHARED_DATA_BASE;
    let fields = [
        (kuser + 0x04, TICK_MULTIPLIER, 4),
        (kuser + 0x260, build, 4),
        (kuser + 0x264, u64::from(version.product_type), 4),
        (kuser + 0x268, 1, 1),
        (kuser + 0x26C, major, 4),
        (kuser + 0x270, minor, 4),
        (os, major, 4),
        (os + 4, minor, 4),
        (os + 8, build, 2),
        (os + 12, u64::from(version.platform_id), 4),
        // As many as the affinity masks have bits.
        (peb + layout.peb_processors, 1, 4),
        (arch.emu_heap_base + layout.heap_flags, HEAP_GROWABLE, 4),
    ];
    for (address, value, size) in fields {
        write_uint(uc, address, value, size)?;
    }
    uc.mem_write(kuser + 0x30, &utf16_bytes(WINDOWS_DIRECTORY))?;
    let pointers = [
        (
            slot(arch, teb, TEB_STACK_BASE),
            arch.stack_base + arch.stack_size,
        ),
        (slot(arch, teb, TEB_STACK_LIMIT), arch.stack_base),
        (slot(arch, teb, TEB_SELF), teb),
        (slot(arch, teb, TEB_PROCESS_ID), PROCESS_ID),
        (slot(arch, teb, TEB_THREAD_ID), THREAD_ID),
        (slot(arch, teb, TEB_PEB), peb),
        (slot(arch, peb, PEB_IMAGE_BASE), process_image.base),
        (slot(arch, peb, PEB_LOADER), arch.peb_ldr_base),
        (slot(arch, peb, PEB_PARAMETERS), parameters),
        (slot(arch, peb, PEB_HEAP), arch.emu_heap_base),
        (stack_pointer, arch.return_sentinel),
    ];
    for (address, value) in pointers {
        put_ptr(uc, arch, address, value)?;
    }
    return Ok((process_image, stack_pointer));
}

/// Gives the thread its copy of the image's thread local data, which Windows
/// makes before the entry point runs. `index` counts the images that have some
/// already. Returns whether this one does.
pub fn initialize_tls<D>(
    uc: &mut Engine<D>,
    pe: &Pe,
    index: u64,
    mut heap_allocate: impl FnMut(&mut Engine<D>, u64) -> Result<u64>,
) -> Result<bool> {
    let arch = for_pe(pe)?;
    let Ok(directory) = pe.directory(IMAGE_DIRECTORY_ENTRY_TLS) else {
        return Ok(false);
    };
    if directory.virtual_address == 0 {
        return Ok(false);
    }
    let address = pe.optional_header.image_base + u64::from(directory.virtual_address);
    let pointers = 4 * arch.ptr_len();
    let block = uc.mem_read_as_vec(address, pointers + 8)?;
    let field = |slot: usize| arch.read_ptr(&block, slot * arch.ptr_len());
    let (start, end, index_address) = (field(0)?, field(1)?, field(2)?);
    let zero_fill = read_u32(&block, pointers)?;
    let characteristics = read_u32(&block, pointers + 4)?;
    let size = end
        .checked_sub(start)
        .ok_or_else(|| error("invalid tls size"))?;
    let alignment = match (characteristics >> TLS_ALIGNMENT_SHIFT) & 0xF {
        0 => TLS_DEFAULT_ALIGNMENT,
        TLS_INVALID_ALIGNMENT => return Err(error("invalid tls alignment")),
        code => 1u64 << (code - 1),
    };
    let request = size + u64::from(zero_fill) + alignment - 1;
    let data = align_up(heap_allocate(uc, request)?, alignment)?;
    if size != 0 {
        let bytes = uc.mem_read_as_vec(start, size as usize)?;
        uc.mem_write(data, &bytes)?;
    }
    let vector_slot = slot(arch, arch.teb_base, TEB_TLS_VECTOR);
    let vector = heap_allocate(uc, (index + 1) * arch.ptr)?;
    if index != 0 {
        let others = read_ptr(uc, arch, vector_slot)?;
        let others = uc.mem_read_as_vec(others, (index * arch.ptr) as usize)?;
        uc.mem_write(vector, &others)?;
    }
    put_ptr(uc, arch, slot(arch, vector, index), data)?;
    write_u32(uc, index_address, index)?;
    put_ptr(uc, arch, vector_slot, vector)?;
    return Ok(true);
}

pub fn setup_process<D>(
    uc: &mut Engine<D>,
    input: &SetupInput,
    format: &dyn ModuleFormat,
    layout: &ProcessLayout,
    wow64: bool,
    prepare: impl FnOnce(&mut Engine<D>, u64) -> Result<()>,
    call_entry: impl FnOnce(&mut Engine<D>, u64, u64) -> Result<()>,
) -> Result<Environment> {
    let arch = format.arch();
    let image = input.pe.mapped_image();
    let image_start = input.pe.optional_header.image_base;
    let image_end = image_start + image.len() as u64;
    map_bytes(uc, image_start, &image)?;
    map_file_view(uc, input.catalog, arch, image_start, image_end)?;
    let modules = map_emu_windows_modules(uc, input.catalog, format, input.import_slots)?;
    let is_dll = input.pe.is_dll();
    let entry = entry_point(input.pe);
    let sample = ModuleImage {
        name: input.name.to_string(),
        base: image_start,
        size: input.pe.optional_header.size_of_image,
        entry,
        path: input.path.to_string(),
    };
    let (sample, library) = if is_dll {
        (None, Some(sample))
    } else {
        (Some(sample), None)
    };
    let (process_image, stack_pointer) =
        map_synthetic_process_state(uc, arch, layout, sample, &input.catalog.windows, prepare)?;
    let loader_data = list_modules(
        uc,
        arch,
        layout.loader_length,
        input.catalog,
        &modules.module_bases,
        (&process_image, library),
    )?;
    for (_, register) in arch.gpr {
        uc.reg_write(*register, 0)?;
    }
    uc.reg_write(arch.sp, stack_pointer)?;
    uc.reg_write(Register::Eflags, FLAGS_RESERVED)?;
    uc.reg_write(arch.ip, entry)?;
    if is_dll {
        call_entry(uc, stack_pointer, image_start)?;
    }
    return Ok(Environment {
        image_start,
        image_end,
        entry,
        is_dll,
        wow64,
        modules,
        process_image,
        loader_data,
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arch::{BIT32, BIT64};
    use crate::guest::{read_uint, read_unicode_string, read_utf16};
    use crate::imports::{ImportKey, SlotMap, Symbol};
    use crate::windows::testing::{catalog, listed_modules, Image, Part};
    use crate::windows::{bit32, bit64};

    const PLATFORMS: [&Arch; 2] = [&BIT64, &BIT32];

    /// An image with nothing but code and room for a few imports.
    fn plain(arch: &Arch, dll: bool) -> Pe {
        let file = Image {
            arch,
            base: 0x40_0000,
            entry: 0x1000,
            dll,
            parts: vec![
                Part::code(".text", vec![0xC3]),
                Part::data(".data", vec![0; 0x100]),
            ],
            directories: Vec::new(),
        };
        return Pe::load(file.build()).unwrap();
    }

    fn names(modules: &[(String, u64, String)]) -> Vec<&str> {
        return modules.iter().map(|(name, _, _)| name.as_str()).collect();
    }

    /// Sets up the process of an input called app.exe or app.dll.
    fn process(pe: &Pe, arch: &'static Arch) -> (Engine<()>, Environment) {
        return process_with(pe, &catalog(arch, &[]), &SlotMap::new());
    }

    fn process_with(
        pe: &Pe,
        catalog: &Catalog,
        import_slots: &SlotMap<ImportKey>,
    ) -> (Engine<()>, Environment) {
        let arch = catalog.arch;
        let name = if pe.is_dll() { "app.dll" } else { "app.exe" };
        let input = SetupInput {
            pe,
            catalog,
            import_slots,
            name,
            path: &format!("C:\\my files\\{}", name),
        };
        if arch.bits == 32 {
            let mut uc = bit32::process::create_engine(catalog, ()).unwrap();
            let environment = bit32::process::setup(&mut uc, &input, &|_| None).unwrap();
            return (uc, environment);
        }
        let mut uc = bit64::process::create_engine(());
        let environment = bit64::process::setup(&mut uc, &input).unwrap();
        return (uc, environment);
    }

    #[test]
    fn the_process_block_leads_to_the_start_parameters() {
        for (arch, handles, directory, image, line, environment, size) in [
            (&BIT64, 0x20, 0x38, 0x60, 0x70, 0x80, 0x3F0),
            (&BIT32, 0x18, 0x24, 0x38, 0x40, 0x48, 0x290),
        ] {
            for (dll, folder, name) in [(false, "C:\\my files\\", "app.exe"), (true, "C:\\", "host.exe")]
            {
                let (uc, _) = process(&plain(arch, dll), arch);
                let field = |address: u64| read_ptr(&uc, arch, address).unwrap();
                let parameters = field(arch.peb_base + 4 * arch.ptr);
                let text = |offset: u64| {
                    let descriptor = parameters + offset;
                    return read_unicode_string(&uc, arch, descriptor, 512).unwrap();
                };
                let path = format!("{}{}", folder, name);
                assert_eq!(text(directory), folder);
                assert_eq!(text(image), path);
                assert_eq!(text(line), command_line(&path));
                let terminated = field(parameters + image + arch.ptr);
                assert_eq!(read_utf16(&uc, terminated).unwrap(), path);

                let expected = utf16_bytes(&format!("{}\0", environment_block()));
                assert_eq!(field(parameters + size), expected.len() as u64);
                let block = field(parameters + environment);
                let found = uc.mem_read_as_vec(block, expected.len()).unwrap();
                assert_eq!(found, expected);
                for (index, (_, handle)) in STANDARD_HANDLES.iter().enumerate() {
                    let address = parameters + handles + index as u64 * arch.ptr;
                    assert_eq!(field(address), *handle);
                }
                assert_eq!(uc.mem_read_as_vec(parameters + 8, 4).unwrap(), [1, 0, 0, 0]);
            }
        }
    }

    /// A debugger check compares these with the values without a debugger.
    #[test]
    fn the_process_heap_has_the_flags_of_windows() {
        for (arch, flags) in [(&BIT64, 0x70), (&BIT32, 0x40)] {
            let (uc, _) = process(&plain(arch, false), arch);
            let heap = read_ptr(&uc, arch, arch.peb_base + 6 * arch.ptr).unwrap();
            assert_eq!(heap, arch.emu_heap_base);
            assert_eq!(read_uint(&uc, heap + flags, 4).unwrap(), 2);
            assert_eq!(read_uint(&uc, heap + flags + 4, 4).unwrap(), 0);
        }
    }

    /// `GetSystemInfo` and `GetWindowsDirectory` say the same.
    #[test]
    fn programs_find_the_system_in_shared_memory() {
        for (arch, processors) in [(&BIT64, 0xB8), (&BIT32, 0x64)] {
            let (uc, _) = process(&plain(arch, false), arch);
            let count = read_uint(&uc, arch.peb_base + processors, 4);
            assert_eq!(count.unwrap(), 1);
            let folder = read_utf16(&uc, KUSER_SHARED_DATA_BASE + 0x30);
            assert_eq!(folder.unwrap(), "C:\\Windows");
        }
    }

    #[test]
    fn a_64_bit_process_has_the_selectors_of_windows() {
        let (uc, _) = process(&plain(&BIT64, false), &BIT64);
        for (register, selector) in [
            (Register::Cs, 0x33),
            (Register::Ss, 0x2B),
            (Register::Ds, 0x2B),
            (Register::Es, 0x2B),
        ] {
            assert_eq!(uc.reg_read(register).unwrap(), selector);
        }
        assert_eq!(uc.reg_read(Register::GsBase).unwrap(), BIT64.teb_base);
    }

    #[test]
    fn modules_are_listed_in_the_order_of_windows() {
        for arch in PLATFORMS {
            let (uc, environment) = process(&plain(arch, false), arch);
            let loaded = listed_modules(&uc, arch, 0);
            assert_eq!(
                names(&loaded),
                [
                    "app.exe",
                    "ntdll.dll",
                    "KERNEL32.DLL",
                    "KERNELBASE.dll",
                    "user32.dll"
                ]
            );
            assert_eq!(listed_modules(&uc, arch, 1), loaded);
            assert_eq!(loaded[0].2, "C:\\my files\\app.exe");
            assert_eq!(loaded[2].2, "C:\\Windows\\System32\\KERNEL32.DLL");
            assert_eq!(
                loaded[2].1,
                environment.modules.module_bases["kernel32.dll"]
            );
            assert_eq!(
                names(&listed_modules(&uc, arch, 2)),
                ["ntdll.dll", "KERNELBASE.dll", "KERNEL32.DLL", "user32.dll"]
            );
        }
    }

    #[test]
    fn a_library_is_listed_beside_its_host() {
        for arch in PLATFORMS {
            let (uc, _) = process(&plain(arch, true), arch);
            let loaded = listed_modules(&uc, arch, 0);
            assert_eq!(loaded[0].0, "host.exe");
            let library = ("app.dll", 0x40_0000, "C:\\my files\\app.dll");
            let found = &loaded[4];
            assert_eq!((found.0.as_str(), found.1, found.2.as_str()), library);
            let initialized = listed_modules(&uc, arch, 2);
            assert_eq!(names(&initialized).last(), Some(&"app.dll"));
            assert_eq!(initialized.len(), loaded.len() - 1);
        }
    }

    #[test]
    fn api_sets_are_listed_as_the_modules_behind_them() {
        for arch in PLATFORMS {
            let mut catalog = catalog(arch, &[]);
            for (contract, host) in [
                ("api-ms-win-core-synch-l1-2-1.dll", "kernelbase.dll"),
                ("api-ms-win-crt-heap-l1-1-0.dll", "ucrtbase.dll"),
            ] {
                let exports = catalog.modules["kernel32.dll"].clone();
                catalog.modules.insert(host.to_string(), exports);
                catalog
                    .api_sets
                    .insert(contract.to_string(), host.to_string());
            }
            let mut slots = SlotMap::new();
            for (slot, name) in [
                (0x40_2000, "api-ms-win-core-synch-l1-2-0.dll"),
                (0x40_2010, "api-ms-win-crt-heap-l1-1-0.dll"),
            ] {
                slots.insert(slot, (name.to_string(), Symbol::Ordinal(1)));
            }
            let (uc, environment) = process_with(&plain(arch, false), &catalog, &slots);
            let loaded = listed_modules(&uc, arch, 0);
            assert_eq!(
                names(&loaded)[3..],
                [
                    "KERNELBASE.dll",
                    "user32.dll",
                    "KERNELBASE.dll",
                    "ucrtbase.dll"
                ]
            );
            assert_eq!(
                loaded[3].1,
                environment.modules.module_bases["kernelbase.dll"]
            );
        }
    }

    #[test]
    fn modules_beyond_the_space_for_them_are_left_out() {
        for arch in PLATFORMS {
            let (mut uc, environment) = process(&plain(arch, false), arch);
            let mut loader = environment.loader_data;
            let last = ModuleImage {
                name: "x.dll".to_string(),
                base: 0x1234_0000,
                size: 0x1000,
                entry: 0,
                path: format!("C:\\{}\\x.dll", "long".repeat(50)),
            };
            for _ in 0..200 {
                loader.add(&mut uc, arch, &last).unwrap();
            }
            let loaded = listed_modules(&uc, arch, 0);
            assert!((50..200).contains(&loaded.len()), "{}", loaded.len());
            assert_eq!(loaded.last().unwrap().2, last.path);
        }
    }

    /// A TLS directory at 0x2000 whose data follows it, and what Windows writes
    /// the index to.
    fn thread_data(arch: &Arch, base: u64) -> (Vec<u8>, u64) {
        let size = 4 * arch.ptr_len() + 8;
        let (template, index) = (base + 0x2000 + size as u64, base + 0x2100);
        let mut data = vec![0u8; 0x104];
        let fields = [template, template + 5, index, 0];
        for (slot, value) in fields.into_iter().enumerate() {
            arch.write_ptr(&mut data, slot * arch.ptr_len(), value)
                .unwrap();
        }
        // 11 zero bytes follow the data, which wants an alignment of 64.
        data[size - 8] = 11;
        data[size - 4..size].copy_from_slice(&0x0070_0000u32.to_le_bytes());
        data[size..size + 5].copy_from_slice(b"local");
        data[0x100..].fill(0xCC);
        return (data, index);
    }

    #[test]
    fn thread_local_data_is_ready_before_the_entry_point() {
        for (arch, pointer_offset) in [(&BIT64, 0x58), (&BIT32, 0x2C)] {
            let (data, index) = thread_data(arch, 0x40_0000);
            let file = Image {
                arch,
                base: 0x40_0000,
                entry: 0x1000,
                dll: false,
                parts: vec![
                    Part::code(".text", vec![0xC3]),
                    Part::data(".data", data),
                ],
                directories: vec![(IMAGE_DIRECTORY_ENTRY_TLS, 0x2000, 0x28)],
            };
            let pe = Pe::load(file.build()).unwrap();
            let (mut uc, _) = process(&pe, arch);
            let mut cursor = arch.emu_heap_base + 0x1010;
            let allocate = |uc: &mut Engine<()>, size: u64| {
                let address = cursor;
                cursor += round_up(size, 16);
                uc.mem_write(address, &vec![0; size as usize])?;
                return Ok(address);
            };
            initialize_tls(&mut uc, &pe, 0, allocate).unwrap();
            let vector = read_ptr(&uc, arch, arch.teb_base + pointer_offset).unwrap();
            let block = read_ptr(&uc, arch, vector).unwrap();
            assert_eq!(block % 64, 0);
            let content = uc.mem_read_as_vec(block, 16).unwrap();
            assert_eq!(content, b"local\0\0\0\0\0\0\0\0\0\0\0");
            assert_eq!(uc.mem_read_as_vec(index, 4).unwrap(), [0; 4]);
        }
    }

    #[test]
    fn the_thread_block_holds_the_slots_of_the_thread() {
        for (arch, slots) in [(&BIT64, 0x1480), (&BIT32, 0xE10)] {
            let pe = plain(arch, false);
            let (mut uc, _) = process(&pe, arch);
            let allocate = |_: &mut _, _| Err(error("nothing to allocate"));
            assert!(!initialize_tls(&mut uc, &pe, 0, allocate).unwrap());
            let size = 64 * arch.ptr_len();
            let content = uc.mem_read_as_vec(arch.teb_base + slots, size).unwrap();
            assert_eq!(content, vec![0; size]);
        }
    }
}
