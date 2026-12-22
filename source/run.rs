use std::collections::{BTreeSet, HashMap, HashSet};
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::time::{Duration, Instant};

use object::pe::{
    IMAGE_DIRECTORY_ENTRY_EXCEPTION, IMAGE_SCN_CNT_INITIALIZED_DATA, IMAGE_SCN_MEM_READ,
    IMAGE_SCN_MEM_WRITE,
};
use serde::Serialize;
use serde_json::json;
use x86rc_emu::Permission;

use crate::api;
use crate::arch::{for_machine, for_pe, Arch};
use crate::binary::{find_all, read_u16, read_u32};
use crate::catalog::Catalog;
use crate::diagnostics::Diagnostics;
use crate::error::{error, Error, Result};
use crate::guest;
use crate::imports::bit64::arx::ArxImportDecoder;
use crate::imports::bootstrap::{address_tables, preserve_import_lookups, AddressTable};
use crate::imports::static_only::{
    find_static_imports, recover_static_imports, static_import_metadata,
};
use crate::imports::xor::{recover_keys, XorImportDecoder};
use crate::imports::{
    backend_for, console_reconstruction, import_address_metadata, plain_import_metadata,
    reconstruct_imports, EntryPoint, Exceptions, ImportKey, ImportRecord, ImportReport,
    ImportTarget, Reconstruction, SlotMap, Symbol, Targets, UnresolvedCall,
};
use crate::log::console;
use crate::metadata;
use crate::pe::dump::dump_pe;
use crate::pe::{word, Pe};
use crate::report::{to_object, Event, EventKind};
use crate::resources;
use crate::tracer::entry::{self, Entry};
use crate::tracer::{loader, runtime, stand_ins};
use crate::tracer::{
    self, add_event, bit64, heap_allocate, map_image_heap, Discovery, Engine, KnownExports,
    Platform, Section, Syscall, Tracer, Unpack, HEAP_ALIGNMENT,
};
use crate::windows::{
    self, collect_imports, handler_key, round_up, Environment, SetupInput, HOST_PATH, PAGE_SIZE,
};
use crate::x86::REP_MOVSB;

/// The protector sets up its runtime in a second or two before it starts the
/// program. A slow computer needs longer, which shows in the time before.
const ENTRY_SEARCH_TIME: Duration = Duration::from_secs(30);

const HEAP_SECTION_NAME: [u8; 8] = *b".heapdmp";
const IMPORT_SECTION_NAME: [u8; 8] = *b".idata\0\0";

pub struct Options<'a> {
    pub input: &'a Path,
    pub output: &'a Path,
    pub trace: Option<&'a Path>,
    pub project_root: &'a Path,
    pub arch: &'static Arch,
    pub single_step: bool,
    pub imports_only: bool,
    pub keep_entry: bool,
}

fn discover(
    uc: &mut Engine,
    pe: &Pe,
    (image_start, image_end): (u64, u64),
    entry: u64,
) -> Result<()> {
    let mut stack_copy_candidates = HashSet::new();
    for section in &pe.sections {
        let section_start = image_start + u64::from(section.virtual_address);
        stack_copy_candidates.extend(
            find_all(pe.section_data(section), &REP_MOVSB)
                .into_iter()
                .map(|offset| section_start + offset as u64),
        );
    }
    let mut sections: Vec<&crate::pe::Section> = pe.sections.iter().collect();
    sections.sort_by_key(|section| section.virtual_address);
    let mut ranges = Vec::new();
    for (index, section) in sections.iter().enumerate() {
        let start = image_start + u64::from(section.virtual_address);
        let end = sections.get(index + 1).map_or(image_end, |next| {
            image_start + u64::from(next.virtual_address)
        });
        ranges.push(Section {
            start,
            end,
            name: section.name_text(),
            raw_size: section.size_of_raw_data.into(),
            raw_offset: section.pointer_to_raw_data.into(),
            virtual_size: section.virtual_size.into(),
        });
    }
    let packed = |section: &crate::pe::Section| {
        section.size_of_raw_data == 0 && section.virtual_size != 0
    };
    let packed_code: Vec<(u64, u64)> = ranges
        .iter()
        .zip(&sections)
        .filter(|(_, section)| packed(section) && section.is_executable())
        .map(|(range, _)| (range.start, range.end))
        .collect();
    // A .bss section has no raw data either, so what makes a file packed is
    // missing code.
    let packed_ranges: Vec<(u64, u64, String)> = ranges
        .iter()
        .zip(&sections)
        .filter(|(_, section)| !packed_code.is_empty() && packed(section))
        .map(|(range, _)| (range.start, range.end, range.name.clone()))
        .collect();
    // The protector puts its sections behind those of the program.
    let protector_code = packed_code
        .last()
        .copied()
        .filter(|_| packed_code.len() > 1);
    // Without packed sections, leaving the vm for another code section is the
    // original entry. An input entered in its code section is a loader instead,
    // whose payload is followed once it is mapped (see `mapped_image`).
    let text_entry = is_text_entrypoint(pe);
    let loader_exit_ranges = ranges
        .iter()
        .zip(&sections)
        .filter(|(range, section)| {
            packed_ranges.is_empty()
                && !text_entry
                && section.is_executable()
                && !(range.start..range.end).contains(&entry)
        })
        .map(|(range, _)| (range.start, range.end, range.name.clone()))
        .collect();
    uc.data_mut().discovery = Discovery {
        entry_address: entry,
        loader: text_entry,
        sections: ranges,
        packed_ranges,
        loader_exit_ranges,
        protector_code,
        stack_copy_candidates,
        encoded_string_keys: Vec::new(),
    };
    return Ok(());
}

fn install_environment(uc: &mut Engine, environment: Environment, input: &Path) -> Result<()> {
    let tracer = uc.data_mut();
    let platform = &tracer.platform;
    let targets: Targets = environment
        .modules
        .target_labels
        .into_iter()
        .map(|(address, key)| {
            let handler = match &key.1 {
                Symbol::Name(name) => api::handler(platform, &handler_key(name)),
                Symbol::Ordinal(_) => None,
            };
            (address, Rc::new(ImportTarget { key, handler }))
        })
        .collect();
    if let Platform::Bit32(state) = &mut tracer.platform {
        state.wow64 = environment.wow64;
    }
    tracer.imports.targets = targets;
    let process = &mut tracer.process;
    process.known = KnownExports::new(
        &environment.modules.module_bases,
        &environment.modules.export_lookup,
    );
    process.export_lookup = environment.modules.export_lookup;
    process.module_paths = environment
        .modules
        .module_bases
        .iter()
        .map(|(name, base)| (*base, tracer.catalog.module_path(name)))
        .collect();
    process
        .module_paths
        .insert(environment.image_start, input.display().to_string());
    process
        .module_paths
        .insert(0, environment.process_image.path.clone());
    if environment.is_dll {
        process
            .module_paths
            .insert(tracer.arch.host_image_base, HOST_PATH.to_string());
    }
    process.module_bases = environment.modules.module_bases;
    return Ok(());
}

/// Points the tracer at the image being unpacked: the input at startup, or a
/// PE image the input mapped into memory itself and transferred control to.
fn adopt_image(uc: &mut Engine, pe: &Pe, image_start: u64, entry: u64) -> Result<()> {
    let image_end = image_start + pe.image_size();
    map_image_heap(
        uc,
        round_up(image_start + pe.next_section_rva()?, PAGE_SIZE),
    )?;
    discover(uc, pe, (image_start, image_end), entry)?;
    let tracer = uc.data_mut();
    if let Platform::Bit64(state) = &mut tracer.platform {
        let directory = pe.directory(IMAGE_DIRECTORY_ENTRY_EXCEPTION)?;
        state.trap_flag = bit64::trap_flag::TrapFlag::new(
            image_start,
            (directory.virtual_address.into(), directory.size.into()),
        );
        tracer.imports.arx = Some(ArxImportDecoder::new(
            image_start,
            image_end,
            &tracer.imports.targets,
        ));
    }
    tracer.process.image_start = image_start;
    tracer.process.image_end = image_end;
    tracer.discovery.encoded_string_keys = recover_keys(&pe.data);
    return Ok(());
}

/// Returns the image a loader mapped and entered when that ended the emulation.
fn mapped_image(uc: &Engine) -> Result<Option<Pe>> {
    let left = uc
        .data()
        .stop_reason()
        .filter(|event| event.kind == EventKind::ModuleExit);
    return match left {
        Some(event) => loader::mapped_image(uc, event.address),
        None => Ok(None),
    };
}

fn enter_mapped_image(uc: &mut Engine, pe: &Pe, entry: u64) -> Result<()> {
    let image_start = pe.optional_header.image_base;
    // Map the image like an input loaded at startup: the tracer owns its page
    // permissions from here on, and protection changes the guest makes to it
    // are reported but not applied.
    uc.mem_protect(image_start, pe.image_size(), Permission::ALL)?;
    // The payload may call back into its loader.
    let unpack = &mut uc.data_mut().unpack;
    let mut followed = std::mem::take(&mut unpack.followed);
    *unpack = Unpack::default();
    followed.retain(|(start, end)| !(*start <= image_start && image_start < *end));
    followed.push(uc.data().image_range());
    uc.data_mut().unpack.followed = followed;
    add_event(
        uc,
        EventKind::MappedImageEntry,
        entry,
        to_object(json!({
            "image_base": image_start,
            "image_size": pe.image_size(),
            "section_count": pe.sections.len(),
        })),
    );
    return adopt_image(uc, pe, image_start, entry);
}

/// Slots in which the program stored the address of a function. The tracer
/// notices the store but not what replaces it, so pointers that were cleared or
/// encoded since are left out.
fn stored_imports(uc: &Engine) -> Result<Vec<ImportRecord>> {
    let tracer = uc.data();
    let writes = &tracer.unpack.resolved_import_writes;
    let mut records: Vec<ImportRecord> = Vec::new();
    for (slot, address) in writes {
        if !guest::read_ptr(uc, tracer.arch, *slot).is_ok_and(|value| value == *address) {
            continue;
        }
        let target = tracer
            .imports
            .targets
            .get(address)
            .ok_or_else(|| error(format!("unknown import target 0x{:X}", address)))?;
        let slot_rva = slot - tracer.process.image_start;
        records.push(ImportRecord::from_key(
            &target.key,
            slot_rva,
            Some(*address),
        ));
    }
    let overwritten = writes.len() - records.len();
    if overwritten != 0 {
        console(&format!(
            "{} overwritten import pointers left out",
            overwritten
        ));
    }
    return Ok(records);
}

/// Imports whose names are not in the image. A payload that the input mapped
/// itself can come without them when the loader has put addresses in their
/// place, but those still tell the functions.
fn bound_imports(
    uc: &Engine,
    tables: &[AddressTable],
    named: &SlotMap<ImportKey>,
) -> Vec<ImportRecord> {
    let tracer = uc.data();
    let mut records: Vec<ImportRecord> = Vec::new();
    for table in tables {
        let mut unknown = 0;
        for (slot, address) in &table.slots {
            if named.contains_key(tracer.process.image_start + slot) {
                continue;
            }
            match tracer.imports.targets.get(address) {
                Some(target) => {
                    records.push(ImportRecord::from_key(&target.key, *slot, Some(*address)))
                }
                None => unknown += 1,
            }
        }
        if unknown != 0 {
            console(&format!(
                "{} imports of {} have unknown addresses",
                unknown, table.library
            ));
        }
    }
    return records;
}

fn import_report(uc: &Engine, import_slots: &SlotMap<ImportKey>) -> Result<ImportReport> {
    let tracer = uc.data();
    let arch = tracer.arch;
    let image_base = tracer.process.image_start;
    let record = |key: &ImportKey, slot: u64, emu_address: u64| {
        ImportRecord::from_key(key, slot - image_base, Some(emu_address))
    };
    let mut target_to_key: HashMap<u64, &ImportKey> = HashMap::new();
    let mut resolved = stored_imports(uc)?;
    let image = uc.mem_read_as_vec(image_base, (tracer.process.image_end - image_base) as usize)?;
    let address_tables = address_tables(&image, arch);
    resolved.extend(bound_imports(uc, &address_tables, import_slots));
    let mut slots: Vec<(u64, &ImportKey)> = import_slots.iter().collect();
    slots.sort_unstable_by_key(|(slot, _)| *slot);
    let mut bootstrap = Vec::with_capacity(slots.len());
    for (slot, key) in slots {
        let (module, symbol) = key;
        let base = tracer
            .process
            .module_bases
            .get(module)
            .copied()
            .ok_or_else(|| error(format!("unknown module {}", module)))?;
        let target = tracer
            .process
            .export_lookup
            .get(&(base, windows::export_key(symbol)))
            .copied()
            .ok_or_else(|| error(format!("export missing for {} {}", module, symbol)))?;
        bootstrap.push(record(key, slot, target));
        target_to_key.insert(target, key);
    }
    // Few of the millions of values in an image are near an import.
    let lowest = target_to_key.keys().min().copied().unwrap_or(u64::MAX);
    let highest = target_to_key.keys().max().copied().unwrap_or(0);
    let mut recovered: Vec<ImportRecord> = Vec::new();
    for section in &tracer.discovery.sections {
        let data = uc.mem_read_as_vec(section.start, (section.end - section.start) as usize)?;
        for offset in (0..data.len().saturating_sub(arch.ptr_len() - 1)).step_by(arch.ptr_len()) {
            let target = arch.read_ptr(&data, offset)?;
            if target < lowest || target > highest {
                continue;
            }
            let Some(key) = target_to_key.get(&target) else {
                continue;
            };
            let slot = section.start + offset as u64;
            if tracer.unpack.resolved_import_writes.get(&slot) == Some(&target)
                || import_slots.contains_key(slot)
            {
                continue;
            }
            recovered.push(record(key, slot, target));
        }
    }
    let arx = tracer
        .imports
        .arx
        .as_ref()
        .filter(|arx| !arx.observations.is_empty());
    let bootstrap_modules: BTreeSet<&str> = import_slots
        .iter()
        .map(|(_, key)| key.0.as_str())
        .chain(address_tables.iter().map(|table| table.library.as_str()))
        .collect();
    let decoder = XorImportDecoder {
        image_base,
        module_bases: &tracer.process.module_bases,
        export_lookup: Some(&tracer.process.export_lookup),
        catalog: &tracer.catalog,
        string_keys: &tracer.discovery.encoded_string_keys,
        bootstrap_modules: &bootstrap_modules,
        arch,
        require_initialized: false,
    };
    let mut encoded = decoder.recover(&image)?.imports;
    // Like the plain pointers, these slots can hold something else by now.
    let listed = encoded.len();
    encoded.retain(|item| arch.add_key(item.encoded_value, item.key) == item.emu_address);
    if encoded.len() != listed {
        console(&format!(
            "{} encoded imports with an invalid slot left out",
            listed - encoded.len()
        ));
    }
    if let Some(arx) = arx.filter(|_| encoded.is_empty()) {
        encoded = arx.recover(&image, &tracer.imports.targets)?;
    }
    return Ok(ImportReport {
        image_base,
        bootstrap_iat: bootstrap,
        resolved_imports: resolved,
        recovered_iat: recovered,
        encoded_imports: encoded,
        stand_ins: Vec::new(),
    });
}

fn emulate(uc: &mut Engine, entry: u64, single_step: bool) -> Result<Option<String>> {
    if single_step {
        return tracer::single_step::run(uc, entry);
    }
    return tracer::page_trap::run(uc, entry);
}

/// Refuses what Windows would not load either: code reaches 2 GB at most, all
/// sections start in the image, and the file is not aligned more than that.
fn ensure_layout(pe: &Pe) -> Result<()> {
    const IMAGE_LIMIT: u64 = 1 << 31;
    let size = pe.image_size();
    if size == 0 || size > IMAGE_LIMIT {
        return Err(error(format!("impossible image size 0x{:x}", size)));
    }
    let outside = |section: &&crate::pe::Section| u64::from(section.virtual_address) >= size;
    if let Some(section) = pe.sections.iter().find(outside) {
        return Err(error(format!("section {} is outside the image", section.name_text())));
    }
    let (file, image) = pe.optional_header.alignments()?;
    if file > image {
        return Err(error(format!("impossible file alignment 0x{:x}", file)));
    }
    return Ok(());
}

fn ensure_arch(pe: &Pe, arch: &Arch) -> Result<()> {
    let actual = for_pe(pe).map_err(|_| error("unsupported binary format"))?;
    if actual.bits != arch.bits {
        return Err(error(if actual.bits == 64 {
            "binary is windows 64 bit remove --32bit"
        } else {
            "binary is windows 32 bit use --32bit"
        }));
    }
    return Ok(());
}

/// The file next to an output that lists its imports.
pub fn report_path(output: &Path) -> PathBuf {
    let mut path = output.as_os_str().to_owned();
    path.push(".imports.json");
    return PathBuf::from(path);
}

fn export(output: &Path, rebuilt: &Pe, metadata: &impl Serialize) -> Result<()> {
    if let Some(parent) = output.parent() {
        fs::create_dir_all(parent)?;
    }
    fs::write(output, rebuilt.data.as_slice())?;
    fs::write(report_path(output), serde_json::to_string_pretty(metadata)?)?;
    console(&format!("saved {}", output.display()));
    return Ok(());
}

fn write_heap_section(uc: &Engine, pe: Pe) -> Result<Pe> {
    let tracer = uc.data();
    let arch = tracer.arch;
    let process = &tracer.process;
    let (start, limit) = process.image_heap;
    // Where the last of the blocks ends that `data` refers to.
    let last_end = |data: &[u8]| -> Result<u64> {
        let mut end = start;
        for offset in (0..data.len().saturating_sub(arch.ptr_len() - 1)).step_by(arch.ptr_len()) {
            let value = arch.read_ptr(data, offset)?;
            if !(start..limit).contains(&value) {
                continue;
            }
            if let Some(size) = process.heap_allocations.get(&value) {
                end = end.max(value + size);
            }
        }
        return Ok(end);
    };
    let mut end = start;
    for section in &pe.sections {
        end = end.max(last_end(pe.section_data(section))?);
    }
    // These can refer to further blocks.
    let mut read = start;
    while read < end {
        let content = uc.mem_read_as_vec(read, (end - read) as usize)?;
        read = round_up(end, HEAP_ALIGNMENT);
        end = end.max(last_end(&content)?);
    }
    if end == start {
        return Ok(pe);
    }
    if start != pe.optional_header.image_base + pe.next_section_rva()? {
        console("loader data left outside the image");
        return Ok(pe);
    }
    let content = uc.mem_read_as_vec(start, (end - start) as usize)?;
    let characteristics = IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_WRITE;
    pe.append_section(HEAP_SECTION_NAME, &content, characteristics)?
        .append_section(IMPORT_SECTION_NAME, &[], characteristics)
}

fn dump(uc: &Engine, pe: &Pe, arch: &Arch, mapped_start: u64) -> Result<Pe> {
    let dumped = dump_pe(
        |address, buffer| Ok(uc.mem_read(address, buffer)?),
        mapped_start,
    )?;
    let dumped = write_heap_section(uc, dumped)?;
    // There is nothing to preserve if the packer has wiped its directory.
    return Ok(preserve_import_lookups(dumped.clone(), pe, arch).unwrap_or(dumped));
}

/// The image at the time its first restored code runs, and the ranges that
/// were restored. The process goes on from there, which changes both.
struct Dump {
    pe: Pe,
    restored: Vec<(u64, u64)>,
}

impl Dump {
    fn new(uc: &Engine, pe: &Pe, arch: &Arch, mapped_start: u64) -> Result<Dump> {
        return Ok(Dump {
            pe: dump(uc, pe, arch, mapped_start)?,
            restored: uc.data().restored_ranges(&uc.mem_dirty_pages()),
        });
    }
}

/// A dump with repaired imports, or as it was if they cannot be repaired. That
/// is still of use.
struct Repaired {
    pe: Pe,
    reconstruction: Reconstruction,
    failure: Option<Error>,
}

fn repair_imports(uc: &Engine, dump: &Dump, report: &ImportReport) -> Repaired {
    let tracer = uc.data();
    let reconstructed = reconstruct_imports(
        backend_for(tracer.arch),
        dump.pe.clone(),
        report,
        &dump.restored,
        Some(&tracer.imports.targets),
    );
    return match reconstructed {
        Ok((pe, reconstruction)) => Repaired {
            pe,
            reconstruction,
            failure: None,
        },
        Err(failure) => Repaired {
            pe: dump.pe.clone(),
            reconstruction: Reconstruction::none(),
            failure: Some(failure),
        },
    };
}

/// Puts back the resources that the protector took out of the file. The rest
/// of it is of use without them too, but the run has to end with the error.
fn restore_resources(pe: Pe) -> (Pe, Result<()>) {
    return match resources::restore(&pe) {
        Ok(Some((restored, count))) => {
            console(&format!("{} encrypted resources restored", count));
            (restored, Ok(()))
        }
        Ok(None) => (pe, Ok(())),
        Err(failure) => {
            console(&format!("encrypted resources left out, {}", failure.0));
            (pe, Err(error("the encrypted resources are not in it")))
        }
    };
}

/// Adds what a dump lacks to it: `pe` is the file it comes from.
fn complete(
    uc: &Engine,
    pe: &Pe,
    rebuilt: Pe,
    reconstruction: &Reconstruction,
    options: &Options,
) -> Pe {
    let module = options.output.file_name().unwrap_or_default();
    let appended = metadata::append(
        uc,
        &rebuilt,
        &reconstruction.patches,
        &module.to_string_lossy(),
    );
    let mut rebuilt = match appended {
        Ok(appended) => appended,
        Err(failure) => {
            console(&format!("devirt output failed {}", failure.0));
            rebuilt
        }
    };
    // This is only in the file and not in the memory that was dumped.
    let overlay = pe.overlay();
    if !overlay.is_empty() {
        console(&format!(
            "kept {} bytes behind the last section",
            overlay.len()
        ));
        rebuilt.data_mut().extend_from_slice(&overlay);
    }
    return rebuilt;
}

fn start(
    options: &Options,
    pe: &Pe,
    file: &Rc<Vec<u8>>,
    catalog: &Rc<Catalog>,
    name: &str,
    import_slots: &SlotMap<ImportKey>,
) -> Result<(Engine, u64)> {
    let arch = options.arch;
    let tracer = Tracer::new(
        arch,
        catalog.clone(),
        options.trace.map(Diagnostics::create).transpose()?,
    );
    let path = options.input.display().to_string();
    let input = SetupInput {
        pe,
        catalog,
        import_slots,
        name,
        path: &path,
    };
    let (mut uc, environment) = if arch.bits == 32 {
        let mut uc = windows::bit32::process::create_engine(catalog, tracer)?;
        let argument_count =
            |symbol: &str| api::bit32::handler(symbol).map(|handler| handler.argument_count);
        let environment = windows::bit32::process::setup(&mut uc, &input, &argument_count)?;
        (uc, environment)
    } else {
        let mut uc = windows::bit64::process::create_engine(tracer);
        let environment = windows::bit64::process::setup(&mut uc, &input)?;
        (uc, environment)
    };
    console("running trace");
    let setup_finished = Instant::now();
    let mapped_start = environment.image_start;
    let entry = environment.entry;
    let loader_data = environment.loader_data;
    install_environment(&mut uc, environment, options.input)?;
    uc.data_mut().process.loader_data = loader_data;
    adopt_image(&mut uc, pe, mapped_start, entry)?;
    windows::initialize_tls(&mut uc, pe, 0, heap_allocate)?;
    let tracer = uc.data_mut();
    tracer.process.files.add_file(name, Rc::clone(file));
    tracer
        .process
        .files
        .add_file(windows::NTDLL, Rc::clone(&catalog.ntdll_bytes));
    let syscalls = catalog
        .syscall_catalog()?
        .into_iter()
        .map(|(number, names)| {
            let handler = names
                .first()
                .and_then(|name| api::handler(&tracer.platform, &handler_key(name)));
            (number, Rc::new(Syscall { names, handler }))
        })
        .collect();
    tracer.imports.syscall_catalog = syscalls;
    console(&format!(
        "finished in {:.1} seconds",
        setup_finished.elapsed().as_secs_f64()
    ));
    return Ok((uc, mapped_start));
}

fn is_text_entrypoint(pe: &Pe) -> bool {
    let entry = u64::from(pe.optional_header.address_of_entry_point);
    let code = pe.sections.iter().find(|section| {
        section.is_executable() && section.characteristics & IMAGE_SCN_MEM_READ.0 != 0
    });
    return code.is_some_and(|section| {
        u64::from(section.virtual_address) <= entry && entry < section.end_rva()
    });
}

/// Emulation stopped at the unpacked entry. `mapped` is the image the input
/// mapped and entered itself when it is a loader for the protected payload;
/// `image_start` is where the unpacked image lives and `stack_pointer` what
/// it was entered with.
struct Emulation {
    uc: Engine,
    image_start: u64,
    stack_pointer: u64,
    report: ImportReport,
    mapped: Option<Pe>,
    duration: Duration,
}

enum Outcome {
    Unpacked(Box<Emulation>),
    /// The image a loader mapped and entered last, which is not packed, as it
    /// was at its entry point. With the imports whose names are not in it.
    Payload(Pe, Vec<ImportRecord>),
}

/// `file` holds the input as it is on disk, which the guest may open, while
/// `pe` can be moved to another base.
fn emulate_to_entry(
    options: &Options,
    pe: &Pe,
    file: &Rc<Vec<u8>>,
    catalog: &Rc<Catalog>,
) -> Result<Outcome> {
    let image_base = pe.optional_header.image_base;
    let entry = windows::entry_point(pe);
    let image_end = image_base + pe.image_size();
    if !(image_base <= entry && entry < image_end) {
        return Err(error("entry outside image"));
    }
    let name = options
        .input
        .file_name()
        .map(|name| name.to_string_lossy().to_string())
        .unwrap_or_default();
    console(&format!("loaded {} entry 0x{:x}", name, entry));
    let text_entry = is_text_entrypoint(pe);
    if text_entry {
        console("entrypoint outside vm, following loader");
    }
    let import_slots = collect_imports(pe)?;
    let (mut uc, mapped_start) = start(options, pe, file, catalog, &name, &import_slots)?;
    let mut stack_pointer = uc.reg_read(options.arch.sp)?;
    let entry = if text_entry && !options.imports_only {
        runtime::connect(&mut uc, &import_slots, entry)?
    } else {
        entry
    };
    let entry_started = Instant::now();
    console("emulating unpacker");
    let mut mapped: Option<(Pe, SlotMap<ImportKey>)> = None;
    let mut entry = entry;
    let failure = loop {
        let failure = emulate(&mut uc, entry, options.single_step)?;
        if failure.is_some() {
            break failure;
        }
        let Some(image) = mapped_image(&uc)? else {
            break None;
        };
        entry = uc.data().stop_reason().map_or(entry, |event| event.address);
        console(&format!(
            "following mapped image 0x{:x} entry 0x{:x}",
            image.optional_header.image_base, entry
        ));
        let slots = collect_imports(&image)?;
        enter_mapped_image(&mut uc, &image, entry)?;
        stack_pointer = uc.reg_read(options.arch.sp)?;
        mapped = Some((image, slots));
    };
    let followed = mapped.is_some();
    let stop_reason = uc.data().stop_reason();
    let reached =
        stop_reason.is_some_and(|event| event.kind == EventKind::EmulationReachedUnpackedEntry);
    if failure.is_some() || !reached {
        let reason = failure
            .unwrap_or_else(|| stop_reason.map_or("no_stop".to_string(), Event::describe));
        let discovery = &uc.data().discovery;
        let plain = discovery.packed_ranges.is_empty() && discovery.loader_exit_ranges.is_empty();
        if let Some((image, named)) = mapped.take().filter(|_| plain) {
            let tables = address_tables(&image.data, options.arch);
            let bound = bound_imports(&uc, &tables, &named);
            return Ok(Outcome::Payload(image, bound));
        }
        if text_entry && !followed {
            return Err(error(format!(
                "entrypoint outside vm and no mapped payload found, stopped by {}",
                reason
            )));
        }
        return Err(error(format!("unpack failed, stopped by {}", reason)));
    }
    let duration = entry_started.elapsed();
    console(&format!(
        "entrypoint reached in {:.1} seconds",
        duration.as_secs_f64()
    ));
    let (import_slots, image_start, mapped) = match mapped {
        Some((image, slots)) => (slots, image.optional_header.image_base, Some(image)),
        None => (import_slots, mapped_start, None),
    };
    let report = import_report(&uc, &import_slots)?;
    return Ok(Outcome::Unpacked(Box::new(Emulation {
        uc,
        image_start,
        stack_pointer,
        report,
        mapped,
        duration,
    })));
}

fn recover_emulated_imports(options: &Options, mut pe: Pe, catalog: &Rc<Catalog>) -> Result<()> {
    let emulation = match emulate_to_entry(options, &pe, &pe.data, catalog)? {
        Outcome::Unpacked(emulation) if emulation.mapped.is_none() => *emulation,
        _ => {
            return Err(error(
                "imports only mode cannot patch a payload the input maps itself, run a full unpack",
            ));
        }
    };
    let Emulation { uc, report, .. } = emulation;
    let arch = options.arch;
    let slots = report
        .encoded_imports
        .iter()
        .map(|record| record.slot_rva)
        .chain(report.resolved_imports.iter().map(|record| record.slot_rva));
    for slot in slots {
        let offset = pe.file_offset(slot, arch.ptr)?;
        let value = guest::read_ptr(&uc, arch, report.image_base + slot)?;
        arch.write_ptr(pe.data_mut(), offset, value)?;
    }
    let ranges: Vec<(u64, u64)> = pe
        .sections
        .iter()
        .map(|section| (u64::from(section.virtual_address), section.end_rva()))
        .collect();
    let evidence = ImportReport {
        recovered_iat: Vec::new(),
        ..report
    };
    let (rebuilt, reconstruction) = reconstruct_imports(
        backend_for(arch),
        pe,
        &evidence,
        &ranges,
        Some(&uc.data().imports.targets),
    )?;
    let (mut rebuilt, resources) = restore_resources(rebuilt);
    // No relocation covers the addresses in the new slots.
    rebuilt.fix_base()?;
    let metadata = import_address_metadata(&rebuilt, &evidence, &reconstruction)?;
    export(options.output, &rebuilt, &metadata)?;
    console_reconstruction(&reconstruction);
    return resources;
}

/// Puts a loader where Windows would, which leaves the address its payload is
/// linked for free. An image that unpacks itself stays at its own base, since
/// that is the one the dump should have.
fn place(pe: Pe, arch: &Arch) -> Pe {
    let next_region = if arch.bits == 64 {
        arch.teb_base
    } else {
        arch.step_area
    };
    let fits = pe.image_size() + arch.emu_heap_size <= next_region - arch.moved_image_base;
    if !is_text_entrypoint(&pe) || !pe.moves_freely() || !fits {
        return pe;
    }
    return pe.rebased(arch.moved_image_base).unwrap_or(pe);
}

/// Whether the dump has the code that is at `rva` now. A packer can restore
/// some of it after the first restored code ran, which is when the dump is
/// taken.
fn holds_code(uc: &Engine, dumped: &Pe, rva: u64) -> bool {
    const LENGTH: u64 = 16;
    let base = dumped.optional_header.image_base;
    return (rva..rva + LENGTH).all(|rva| {
        let kept = dumped.bytes_at(rva, 1).map_or(0, |byte| byte[0]);
        let code = uc.mem_read_as_vec(base + rva, 1);
        return code.map_or(true, |byte| byte[0] == kept);
    });
}

/// Finds where the program starts, so that the dump starts there as well
/// instead of unpacking itself again.
fn find_entry(
    uc: &mut Engine,
    options: &Options,
    stack_pointer: u64,
    time: Duration,
    dumped: &Pe,
) -> Result<Option<u32>> {
    let base = dumped.optional_header.image_base;
    console("searching original entry");
    let entry = entry::find(uc, stack_pointer, time, |uc, address| {
        emulate(uc, address, options.single_step)
    });
    let (address, state) = match entry {
        Entry::Program(address) => (address, "original entry"),
        Entry::Protected(address) => (address, "original entry is protected, entered"),
        Entry::Unknown(reason) => {
            console(&format!("original entry not found, stopped by {}", reason));
            return Ok(None);
        }
    };
    let rva = word(address - base)?;
    let section = dumped.section_by_rva(rva.into());
    let name = section.map(|section| section.name_text());
    let place = format!("{} at 0x{:x} in {}", state, rva, name.unwrap_or_default());
    if !holds_code(uc, dumped, rva.into()) {
        console(&format!("{}, but restored after the dump, which lacks it", place));
        return Ok(None);
    }
    console(&place);
    return Ok(Some(rva));
}

/// Looks among the functions that protected calls lead to for those that stand
/// in for an import. Returns whether there are any, which are added to the
/// report. The process has to be at the entry point of the program.
fn find_stand_ins(
    uc: &mut Engine,
    options: &Options,
    stack_pointer: u64,
    calls: &[UnresolvedCall],
    report: &mut ImportReport,
) -> bool {
    let targets: BTreeSet<u64> = calls.iter().filter_map(|call| call.target_rva).collect();
    let functions = targets.into_iter().map(|rva| report.image_base + rva);
    report.stand_ins = stand_ins::identify(uc, functions, stack_pointer, |uc, address| {
        emulate(uc, address, options.single_step)
    });
    return !report.stand_ins.is_empty();
}

/// Writes a payload that was only hidden by its loader. Its own import table
/// is still there, so nothing has to be rebuilt unless the loader has replaced
/// the only names in it by addresses, which `bound` tells.
fn write_payload(options: &Options, image: &Pe, bound: Vec<ImportRecord>) -> Result<()> {
    let base = image.optional_header.image_base;
    console("payload is not packed, writing it as it was mapped");
    let read = |address: u64, buffer: &mut [u8]| {
        let start = (address - base) as usize;
        let content = image.data.get(start..start + buffer.len());
        buffer.copy_from_slice(content.ok_or_else(|| error("payload image is truncated"))?);
        return Ok(());
    };
    let mut payload = dump_pe(read, base)?;
    if !bound.is_empty() {
        let ranges: Vec<(u64, u64)> = payload
            .sections
            .iter()
            .map(|section| (u64::from(section.virtual_address), section.end_rva()))
            .collect();
        let report = ImportReport {
            image_base: base,
            bootstrap_iat: Vec::new(),
            resolved_imports: bound,
            recovered_iat: Vec::new(),
            encoded_imports: Vec::new(),
            stand_ins: Vec::new(),
        };
        let backend = backend_for(options.arch);
        match reconstruct_imports(backend, payload.clone(), &report, &ranges, None) {
            Ok((rebuilt, _)) => payload = rebuilt,
            Err(failure) => console(&format!("its imports were not rebuilt, {}", failure.0)),
        }
    }
    payload.fix_base()?;
    let metadata = plain_import_metadata(&payload)?;
    return export(options.output, &payload, &metadata);
}

fn unpack(options: &Options, pe: Pe, catalog: &Rc<Catalog>) -> Result<()> {
    let file = Rc::clone(&pe.data);
    let pe = place(pe, options.arch);
    let emulation = match emulate_to_entry(options, &pe, &file, catalog)? {
        Outcome::Unpacked(emulation) => *emulation,
        Outcome::Payload(image, bound) => return write_payload(options, &image, bound),
    };
    let Emulation {
        mut uc,
        image_start,
        stack_pointer,
        mut report,
        mapped,
        duration,
    } = emulation;
    let pe = mapped.as_ref().unwrap_or(&pe);
    if uc.data().discovery.packed_ranges.is_empty() {
        return Err(error(
            "file not packed, use --imports_only to repair the imports of an unpacked one",
        ));
    }
    console("rebuilding binary");
    let failed = |failure: Error| error(format!("export failed {}", failure.0));
    let dump = Dump::new(&uc, pe, options.arch, image_start).map_err(failed)?;
    let mut repaired = repair_imports(&uc, &dump, &report);
    let time = ENTRY_SEARCH_TIME + duration;
    let original = find_entry(&mut uc, options, stack_pointer, time, &dump.pe).map_err(failed)?;
    if original.is_some() {
        let calls = &repaired.reconstruction.unresolved_calls;
        if find_stand_ins(&mut uc, options, stack_pointer, calls, &mut report) {
            // Both are as large as the output.
            drop(repaired);
            repaired = repair_imports(&uc, &dump, &report);
        }
    }
    drop(dump);
    let Repaired {
        pe: repaired,
        reconstruction,
        failure,
    } = repaired;
    let (repaired, resources) = restore_resources(repaired);
    let mut rebuilt = complete(&uc, pe, repaired, &reconstruction, options);
    let mut metadata =
        import_address_metadata(&rebuilt, &report, &reconstruction).map_err(failed)?;
    let packer = rebuilt.optional_header.address_of_entry_point;
    metadata.entry_point = Some(EntryPoint::new(original, packer));
    if let Some(rva) = original.filter(|_| !options.keep_entry) {
        rebuilt.set_entry_point(rva).map_err(failed)?;
    }
    rebuilt.fix_base().map_err(failed)?;
    export(options.output, &rebuilt, &metadata).map_err(failed)?;
    if let Some(failure) = failure {
        return Err(error(format!(
            "the imports in it were not rebuilt, {}",
            failure.0
        )));
    }
    console_reconstruction(&reconstruction);
    match reconstruction.exceptions {
        Exceptions::Cleared => console("exception directory cleared"),
        Exceptions::Repaired { dropped } if dropped != 0 => {
            console(&format!("exception entries dropped {}", dropped))
        }
        Exceptions::Repaired { .. } => {}
    }
    return resources;
}

fn recover_imports(options: &Options, pe: Pe, catalog: &Rc<Catalog>) -> Result<()> {
    let recovered = find_static_imports(&pe, catalog, options.arch)?;
    if recovered.imports.is_empty() {
        return recover_emulated_imports(options, pe, catalog);
    }
    let (rebuilt, reconstruction) = recover_static_imports(pe, options.arch, &recovered)?;
    let (mut rebuilt, resources) = restore_resources(rebuilt);
    rebuilt.fix_base()?;
    let metadata = static_import_metadata(&rebuilt, &recovered, &reconstruction)?;
    export(options.output, &rebuilt, &metadata)?;
    console_reconstruction(&reconstruction);
    return resources;
}

pub fn run(options: &Options) -> Result<()> {
    let started = Instant::now();
    let bytes = fs::read(options.input)?;
    let pe = if options.imports_only {
        Pe::parse(bytes)?
    } else {
        Pe::load(bytes)?
    };
    ensure_arch(&pe, options.arch)?;
    ensure_layout(&pe)?;
    let mut catalog = Catalog::open(options.project_root, options.arch)?;
    catalog.add_local_modules(options.input);
    let catalog = Rc::new(catalog);
    if options.imports_only {
        recover_imports(options, pe, &catalog)?;
    } else {
        unpack(options, pe, &catalog)?;
    }
    console(&format!(
        "{:.1} seconds elapsed",
        started.elapsed().as_secs_f64()
    ));
    return Ok(());
}

/// Reads the architecture from the headers of the file.
pub fn detect_arch(input: &Path) -> Result<&'static Arch> {
    const HEADER_LIMIT: u64 = 0x1_0000;
    const NT_OFFSET: usize = 0x3C;
    let mut headers = Vec::new();
    fs::File::open(input)?
        .take(HEADER_LIMIT)
        .read_to_end(&mut headers)?;
    let machine = read_u32(&headers, NT_OFFSET)
        .and_then(|offset| read_u16(&headers, offset as usize + 4))
        .map_err(|_| error("not a windows executable"))?;
    return for_machine(machine).map_err(|_| error("unsupported binary format"));
}

pub fn project_root() -> PathBuf {
    return PathBuf::from(env!("CARGO_MANIFEST_DIR"));
}

#[cfg(test)]
mod tests {
    use object::pe::{
        IMAGE_DIRECTORY_ENTRY_IMPORT, IMAGE_DLLCHARACTERISTICS_DYNAMIC_BASE,
        IMAGE_DLLCHARACTERISTICS_FORCE_INTEGRITY,
    };
    use object::LittleEndian as LE;

    use super::*;
    use crate::arch::{BIT32, BIT64};
    use crate::imports::import_slots;
    use crate::pe::{headers_mut, with_optional};
    use crate::testing::{
        hidden_resources, image, options, xor_table, xor_text, Folder, PeBuilder, CODE, DATA,
    };

    const TEXT: u64 = 0x1000;
    const LOADER: u64 = 0x3000;
    const STORED: u64 = LOADER + 0x100;
    const IMPORTS: u64 = LOADER + 0x200;
    const IMPORTED: u64 = IMPORTS + 0x60;
    const ENTRY: u64 = TEXT + 0x10;
    const SLOT: u64 = TEXT + 0x18;

    fn relative(at: u64, target: u64) -> [u8; 4] {
        return (target.wrapping_sub(at + 4) as u32).to_le_bytes();
    }

    /// What a packer adds: code that copies the program back and starts it.
    fn loader(arch: &Arch, base: u64, size: u64, first: &[u8]) -> Vec<u8> {
        let mut code = first.to_vec();
        for (opcode, short, target) in [(0x3D, 0xBF, TEXT), (0x35, 0xBE, STORED)] {
            if arch.bits == 64 {
                // lea rdi/rsi, [rip+target]
                code.extend([0x48, 0x8D, opcode]);
                code.extend(relative(LOADER + code.len() as u64, target));
            } else {
                // mov edi/esi, target
                code.push(short);
                code.extend(((base + target) as u32).to_le_bytes());
            }
        }
        code.push(0xB9); // mov ecx, size
        code.extend((size as u32).to_le_bytes());
        code.extend(REP_MOVSB);
        for (opcode, target) in [(0xA1, IMPORTED), (0xA3, SLOT)] {
            // mov rax, [imported]; mov [slot], rax
            if arch.bits == 64 {
                code.extend([0x48, if opcode == 0xA1 { 0x8B } else { 0x89 }, 0x05]);
                code.extend(relative(LOADER + code.len() as u64, target));
            } else {
                code.push(opcode);
                code.extend(((base + target) as u32).to_le_bytes());
            }
        }
        code.push(0xE9); // jmp entry
        code.extend(relative(LOADER + code.len() as u64, ENTRY));
        return code;
    }

    /// Import directory of the packer with VirtualProtect from kernel32.
    fn imports(arch: &Arch) -> Vec<u8> {
        let (lookup, name, module) = (IMPORTS + 0x40, IMPORTS + 0x80, IMPORTS + 0xA0);
        let mut data = vec![0u8; 0xC0];
        for (offset, value) in [(0, lookup), (12, module), (16, IMPORTED)] {
            data[offset..offset + 4].copy_from_slice(&(value as u32).to_le_bytes());
        }
        arch.write_ptr(&mut data, 0x40, name).unwrap();
        arch.write_ptr(&mut data, 0x60, name).unwrap();
        data[0x82..0x90].copy_from_slice(b"VirtualProtect");
        data[0xA0..0xAC].copy_from_slice(b"kernel32.dll");
        return data;
    }

    fn packed(arch: &Arch, base: u64, program: &[u8]) -> Pe {
        return packed_after(arch, base, program, &[]);
    }

    /// Like `packed`, with a packer that runs the code in `first` before.
    fn packed_after(arch: &Arch, base: u64, program: &[u8], first: &[u8]) -> Pe {
        let mut protector = loader(arch, base, program.len() as u64, first);
        protector.resize((STORED - LOADER) as usize, 0xCC);
        protector.extend_from_slice(program);
        protector.resize((IMPORTS - LOADER) as usize, 0xCC);
        protector.extend(imports(arch));
        let sections: [(&[u8], &[u8]); 3] =
            [(b".text", &[]), (b".vmp0", &[]), (b".vmp1", &protector)];
        let mut pe = image(arch, base, LOADER as u32, &sections);
        let headers = headers_mut(pe.data_mut()).unwrap();
        let directory = &mut headers.directories[IMAGE_DIRECTORY_ENTRY_IMPORT];
        directory.virtual_address.set(LE, IMPORTS as u32);
        directory.size.set(LE, 40);
        return Pe::parse(pe.take_data()).unwrap();
    }

    struct Written {
        result: Result<()>,
        output: Pe,
        metadata: String,
    }

    /// Runs the tool on `pe` and reads the files it writes.
    fn unpacked(name: &str, arch: &'static Arch, pe: &Pe, keep_entry: bool) -> Written {
        return written(name, arch, pe, |options| options.keep_entry = keep_entry);
    }

    /// The same with other options.
    fn written(name: &str, arch: &'static Arch, pe: &Pe, change: impl Fn(&mut Options)) -> Written {
        let folder = Folder::new(&format!("{}-{}", name, arch.bits));
        let (input, output) = (folder.join("packed.exe"), folder.join("out.exe"));
        fs::write(&input, pe.data.as_slice()).unwrap();
        let mut options = options(detect_arch(&input).unwrap(), &input, &output);
        change(&mut options);
        let result = run(&options);
        let written = Pe::parse(fs::read(&output).unwrap()).unwrap();
        let metadata = fs::read_to_string(folder.join("out.exe.imports.json")).unwrap();
        return Written {
            result,
            output: written,
            metadata,
        };
    }

    /// Calls the import through its slot, which follows the code.
    fn program(arch: &Arch, base: u64) -> Vec<u8> {
        let mut program = vec![0x90; 0x20];
        let target = if arch.bits == 64 {
            relative(ENTRY + 2, SLOT)
        } else {
            ((base + SLOT) as u32).to_le_bytes()
        };
        program[0x10..0x12].copy_from_slice(&[0xFF, 0x15]);
        program[0x12..0x16].copy_from_slice(&target);
        program[0x16] = 0xC3;
        return program;
    }

    fn called_slot(arch: &Arch, pe: &Pe) -> u64 {
        let code = pe.bytes_at(ENTRY, 6).unwrap();
        assert_eq!(code[..2], [0xFF, 0x15]);
        let target = u64::from(read_u32(code, 2).unwrap());
        if arch.bits == 64 {
            return ENTRY + 6 + target;
        }
        return target - pe.optional_header.image_base;
    }

    #[test]
    fn a_packed_program_is_restored_and_starts_at_its_entry() {
        for (arch, base) in [(&BIT64, 0x1_4000_0000), (&BIT32, 0x40_0000)] {
            let input = packed(arch, base, &program(arch, base));
            let Written {
                result,
                output,
                metadata,
            } = unpacked("restored", arch, &input, false);
            result.unwrap();
            let entry = output.optional_header.address_of_entry_point;
            assert_eq!(u64::from(entry), ENTRY);
            assert_eq!(output.optional_header.image_base, base);
            assert!(metadata.contains("\"original_rva\": \"0x1010\""), "{}", metadata);
            assert!(metadata.contains("\"packer_rva\": \"0x3000\""), "{}", metadata);

            let slot = called_slot(arch, &output);
            assert_ne!(slot, SLOT);
            let slots = collect_imports(&output).unwrap();
            let (module, symbol) = slots.get(base + slot).unwrap();
            assert_eq!(module, "kernel32.dll");
            assert_eq!(symbol, &Symbol::Name("VirtualProtect".to_string()));
        }
    }

    #[test]
    fn a_dump_without_imports_is_still_written() {
        for (arch, base) in [(&BIT64, 0x1_4000_0000), (&BIT32, 0x40_0000)] {
            let mut program = vec![0x90; 0x18];
            program[0x10..0x13].copy_from_slice(&[0x31, 0xC0, 0xC3]); // xor eax, eax; ret
            let mut input = packed(arch, base, &program);
            // Without the store the program gets no import.
            let store = input.file_offset(LOADER, 0x40).unwrap() + if arch.bits == 64 { 28 } else { 22 };
            let length = if arch.bits == 64 { 7 } else { 5 };
            input.data_mut()[store..store + length].fill(0x90);
            let input = Pe::parse(input.take_data()).unwrap();
            let outcome = unpacked("plain", arch, &input, false);
            let message = outcome.result.err().unwrap().0;
            assert!(message.contains("no imports recovered"), "{}", message);
            let entry = outcome.output.optional_header.address_of_entry_point;
            assert_eq!(u64::from(entry), ENTRY);
            assert_eq!(outcome.output.bytes_at(TEXT, program.len()).unwrap(), program);
        }
    }

    #[test]
    fn an_entry_the_dump_lacks_is_not_used() {
        for (arch, base) in [(&BIT64, 0x1_4000_0000), (&BIT32, 0x40_0000)] {
            // The packer writes a function of its runtime, a ret, and calls
            // it before it restores the program.
            let mut first = vec![0xC6, 0x05]; // mov byte [VMP0], 0C3h
            first.extend(if arch.bits == 64 {
                relative(LOADER + 3, VMP0)
            } else {
                ((base + VMP0) as u32).to_le_bytes()
            });
            first.extend([0xC3, 0xE8]);
            first.extend(relative(LOADER + first.len() as u64, VMP0));
            let input = packed_after(arch, base, &program(arch, base), &first);
            let outcome = unpacked("late", arch, &input, false);
            let output = outcome.output;
            assert!(output.bytes_at(ENTRY, 2).is_err());
            let entry = output.optional_header.address_of_entry_point;
            assert_eq!(u64::from(entry), LOADER);
            assert!(outcome.metadata.contains("\"original_rva\": null"));
        }
    }

    #[test]
    fn the_entry_of_the_packer_can_be_kept() {
        let base = 0x1_4000_0000;
        let input = packed(&BIT64, base, &program(&BIT64, base));
        let outcome = unpacked("kept", &BIT64, &input, true);
        outcome.result.unwrap();
        let entry = outcome.output.optional_header.address_of_entry_point;
        assert_eq!(u64::from(entry), LOADER);
        assert!(outcome.metadata.contains("\"original_rva\": \"0x1010\""));
    }

    #[test]
    fn a_trace_is_made_when_there_is_something_to_trace() {
        const KEY: u32 = 0x1D10_2819;
        let folder = Folder::new("traced");
        let (input, trace) = (folder.join("input.exe"), folder.join("trace"));
        // Its imports are found without running anything.
        let mut builder = PeBuilder::new(&BIT64);
        let slot = builder.section(".data", DATA, &[0; 0x10]);
        let mut tables = xor_text(KEY, "NtQueryInformationProcess");
        let address = builder.next_rva() + tables.len() as u64;
        tables.extend(xor_table(KEY, address, "KERNEL32.dll", &[("Sleep", slot, 1)]));
        builder.section(".vmp0", DATA, &tables);
        builder.imports(true, &[("KERNEL32.dll", &["Beep"])]);
        let base = 0x1_4000_0000;
        let packed = packed(&BIT64, base, &program(&BIT64, base));
        for (imports_only, content) in [(true, builder.build()), (false, packed.data.to_vec())] {
            fs::write(&input, content).unwrap();
            let result = run(&Options {
                trace: Some(&trace),
                imports_only,
                ..options(&BIT64, &input, &folder.join("output.exe"))
            });
            result.unwrap();
            assert_eq!(trace.join("events.jsonl").exists(), !imports_only);
            assert_eq!(trace.exists(), !imports_only);
        }
    }

    #[test]
    fn a_result_without_the_resources_is_not_a_success() {
        const KEY: u32 = 0x1D10_2819;
        let folder = Folder::new("left-out");
        let (input, output) = (folder.join("input.exe"), folder.join("output.exe"));
        let mut builder = PeBuilder::new(&BIT64);
        let slot = builder.section(".data", DATA, &[0; 0x10]);
        let mut content = xor_text(KEY, "NtQueryInformationProcess");
        let address = builder.next_rva() + content.len() as u64;
        content.extend(xor_table(KEY, address, "KERNEL32.dll", &[("Sleep", slot, 1)]));
        let address = builder.next_rva() + content.len() as u64;
        content.extend(hidden_resources(KEY, address, &[("#10", "#1", 1033, b"content")]));
        builder.section(".vmp0", CODE, &content);
        builder.imports(true, &[("KERNEL32.dll", &["Beep"])]);
        // The header has room for one more section, and then for none.
        for (added, complete) in [(11, true), (1, false)] {
            for _ in 0..added {
                builder.packed_section(".bss", DATA, &[], 0x1000);
            }
            fs::write(&input, builder.build()).unwrap();
            let result = run(&Options {
                imports_only: true,
                ..options(&BIT64, &input, &output)
            });
            let written = Pe::parse(fs::read(&output).unwrap()).unwrap();
            assert_eq!(find_all(&written.data, b"content").len(), usize::from(complete));
            let message = result.err().map(|failure| failure.0);
            let expected = "the encrypted resources are not in it".to_string();
            assert_eq!(message, (!complete).then_some(expected));
        }
    }

    const MAPPER: u64 = 0x1_4000_0000;
    /// A function of the mapper that returns to its caller.
    const CALLBACK: u64 = MAPPER + TEXT + 0x1F0;

    /// A program that maps `payload` at `target` and jumps to its entry point,
    /// as a crypter does.
    fn mapper(payload: &Pe, target: u64) -> Pe {
        return mapper_through(payload, target, None);
    }

    /// Like `mapper`, jumping through a stub at `shellcode` that the program
    /// writes into memory of its own.
    fn mapper_through(payload: &Pe, target: u64, shellcode: Option<u64>) -> Pe {
        const IMAGE: u64 = 0x2000;
        let stored = payload.memory_image().unwrap();
        let size = (stored.len() as u32).to_le_bytes();
        let entry = u64::from(payload.optional_header.address_of_entry_point);
        let mut code = vec![0x48, 0x83, 0xEC, 0x28]; // sub rsp, 28h
        let allocate = |code: &mut Vec<u8>, address: u64, size: [u8; 4]| {
            code.extend([0x48, 0xB9]); // mov rcx, address
            code.extend(address.to_le_bytes());
            code.push(0xBA); // mov edx, size
            code.extend(size);
            code.extend([0x41, 0xB8, 0x00, 0x30, 0x00, 0x00]); // mov r8d, 3000h
            code.extend([0x41, 0xB9, 0x40, 0x00, 0x00, 0x00]); // mov r9d, 40h
            code.extend([0xFF, 0x15]); // call [VirtualAlloc]
            code.extend(relative(TEXT + code.len() as u64, TEXT + 0x260));
        };
        if let Some(address) = shellcode {
            allocate(&mut code, address, 0x1000u32.to_le_bytes());
            // mov dword [rax], E0FF9090h: nop; nop; jmp rax
            code.extend([0xC7, 0x00, 0x90, 0x90, 0xFF, 0xE0]);
        }
        allocate(&mut code, target, size);
        code.extend([0x48, 0x89, 0xC7]); // mov rdi, rax
        code.extend([0x48, 0x8D, 0x35]); // lea rsi, [image]
        code.extend(relative(TEXT + code.len() as u64, IMAGE));
        code.push(0xB9); // mov ecx, size
        code.extend(size);
        code.extend(REP_MOVSB);
        // The only import that this program can resolve for the payload.
        for (slot, (_, symbol)) in import_slots(payload).unwrap().iter() {
            if symbol.to_string() == "VirtualAlloc" {
                code.extend([0x48, 0x8B, 0x0D]); // mov rcx, [VirtualAlloc]
                code.extend(relative(TEXT + code.len() as u64, TEXT + 0x260));
                code.extend([0x48, 0xB8]); // mov rax, slot
                code.extend((target + slot).to_le_bytes());
                code.extend([0x48, 0x89, 0x08]); // mov [rax], rcx
            }
        }
        code.extend([0x48, 0x83, 0xC4, 0x28]); // add rsp, 28h
        code.extend([0x48, 0xB8]); // mov rax, entry
        code.extend((target + entry).to_le_bytes());
        code.extend([0x49, 0xBA]); // mov r10, first
        code.extend(shellcode.unwrap_or(target + entry).to_le_bytes());
        code.extend([0x41, 0xFF, 0xE2]); // jmp r10
        code.resize(0x1F0, 0xCC);
        code.push(0xC3); // the callback: ret
        code.resize(0x200, 0xCC);
        let mut directory = imports(&BIT64);
        let moved = (TEXT + 0x200).wrapping_sub(IMPORTS);
        for offset in [0, 12, 16, 0x40, 0x60] {
            let value = read_u32(&directory, offset).unwrap().wrapping_add(moved as u32);
            directory[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
        }
        directory[0x82..0x90].copy_from_slice(b"VirtualAlloc\0\0");
        code.extend(directory);
        let sections: [(&[u8], &[u8]); 2] = [(b".text", &code), (b".data", &stored)];
        let mut pe = image(&BIT64, MAPPER, TEXT as u32, &sections);
        let headers = headers_mut(pe.data_mut()).unwrap();
        let directory = &mut headers.directories[IMAGE_DIRECTORY_ENTRY_IMPORT];
        directory.virtual_address.set(LE, (TEXT + 0x200) as u32);
        directory.size.set(LE, 40);
        return Pe::parse(pe.take_data()).unwrap();
    }

    #[test]
    fn a_payload_a_loader_maps_is_unpacked() {
        let base = 0x1_8000_0000;
        let payload = packed(&BIT64, base, &program(&BIT64, base));
        // The loader resolves the import of the payload to nothing, so only
        // the restored code is left to check.
        let written = unpacked("mapped", &BIT64, &mapper(&payload, base), false);
        let entry = written.output.optional_header.address_of_entry_point;
        assert_eq!(u64::from(entry), ENTRY);
        assert_eq!(written.output.optional_header.image_base, base);
        assert_eq!(written.output.bytes_at(ENTRY, 2).unwrap(), [0xFF, 0x15]);
    }

    #[test]
    fn a_payload_is_followed_through_shellcode() {
        let base = 0x1_8000_0000;
        let payload = packed(&BIT64, base, &program(&BIT64, base));
        let input = mapper_through(&payload, base, Some(0x1_9000_0000));
        let written = unpacked("shellcode", &BIT64, &input, false);
        let entry = written.output.optional_header.address_of_entry_point;
        assert_eq!(u64::from(entry), ENTRY);
        assert_eq!(written.output.bytes_at(ENTRY, 2).unwrap(), [0xFF, 0x15]);
    }

    #[test]
    fn a_payload_can_call_its_loader() {
        let base = 0x1_8000_0000;
        let mut call = vec![0x48, 0xB8]; // mov rax, callback
        call.extend(CALLBACK.to_le_bytes());
        call.extend([0xFF, 0xD0]); // call rax
        let payload = packed_after(&BIT64, base, &program(&BIT64, base), &call);
        let written = unpacked("callback", &BIT64, &mapper(&payload, base), false);
        let entry = written.output.optional_header.address_of_entry_point;
        assert_eq!(u64::from(entry), ENTRY);
    }

    #[test]
    fn a_payload_that_is_not_packed_is_written_as_mapped() {
        let base = 0x1_8000_0000;
        let code = [0x31, 0xC0, 0xC3]; // xor eax, eax; ret
        let payload = image(&BIT64, base, TEXT as u32, &[(b".text", &code)]);
        let written = unpacked("plain-payload", &BIT64, &mapper(&payload, base), false);
        written.result.unwrap();
        let header = written.output.optional_header;
        assert_eq!(header.image_base, base);
        assert_eq!(u64::from(header.address_of_entry_point), TEXT);
        assert_eq!(written.output.bytes_at(TEXT, 3).unwrap(), code);
    }

    #[test]
    fn a_plain_payload_without_lookup_tables_keeps_its_imports() {
        for lookups in [true, false] {
            let base = 0x1_8000_0000;
            let mut builder = PeBuilder::new(&BIT64);
            builder.image_base = base;
            builder.section(".text", CODE, &[0x31, 0xC0, 0xC3]); // xor eax, eax; ret
            builder.imports(lookups, &[("kernel32.dll", &["VirtualAlloc"])]);
            let payload = Pe::parse(builder.build()).unwrap();
            let input = mapper(&payload, base);
            let written = unpacked("bound-payload", &BIT64, &input, false);
            written.result.unwrap();
            let imports = import_slots(&written.output).unwrap();
            let names: Vec<_> = imports.iter().map(|(_, key)| key.1.to_string()).collect();
            assert_eq!(names, ["VirtualAlloc"], "with lookup tables: {}", lookups);
        }
    }

    #[test]
    fn an_impossible_image_size_is_refused() {
        let base = 0x1_4000_0000;
        let mut pe = packed(&BIT64, base, &program(&BIT64, base));
        with_optional!(headers_mut(pe.data_mut()).unwrap().optional, |optional| {
            optional.size_of_image.set(LE, 0xFFFF_F000)
        });
        let folder = Folder::new("size");
        let input = folder.join("input.exe");
        fs::write(&input, pe.data.as_slice()).unwrap();
        let result = run(&options(&BIT64, &input, &folder.join("output.exe")));
        assert_eq!(result.err().unwrap().0, "impossible image size 0xfffff000");
    }

    #[test]
    fn a_layout_windows_does_not_load_is_refused() {
        let base = 0x1_4000_0000;
        let folder = Folder::new("layout");
        let input = folder.join("input.exe");
        for (imports_only, expected) in [
            (false, "section .vmp0 is outside the image"),
            (true, "impossible file alignment 0x40000000"),
        ] {
            let mut pe = packed(&BIT64, base, &program(&BIT64, base));
            let headers = headers_mut(pe.data_mut()).unwrap();
            if imports_only {
                with_optional!(headers.optional, |optional| {
                    optional.file_alignment.set(LE, 0x4000_0000)
                });
            } else {
                headers.sections[1].virtual_address.set(LE, 0x8000_0000);
            }
            fs::write(&input, pe.data.as_slice()).unwrap();
            let result = run(&Options {
                imports_only,
                ..options(&BIT64, &input, &folder.join("output.exe"))
            });
            assert_eq!(result.err().unwrap().0, expected);
        }
    }

    const VMP0: u64 = 0x2000;
    const RUNTIME_READY: u64 = TEXT + 0x40;
    const BOUND_SLOT: u64 = TEXT + 0x48;
    const FIND: u64 = VMP0 + 0x100;
    const LOAD: u64 = VMP0 + 0x140;

    /// An instruction with an address relative to the one behind it.
    fn reaching(at: u64, opcode: &[u8], target: u64, rest: &[u8]) -> Vec<u8> {
        let next = at + (opcode.len() + 4 + rest.len()) as u64;
        let distance = (target.wrapping_sub(next) as u32).to_le_bytes();
        return [opcode, &distance, rest].concat();
    }

    /// The code section and the first section of the protector as they are in
    /// memory. The program loads a resource. The protector took the resources
    /// out and has functions of its own called instead of the imports, which
    /// only work after its runtime was started.
    fn restored_sections(base: u64, resources: &[(&str, &str, u16, &[u8])], imports: [u64; 2]) -> Vec<u8> {
        let mut memory = vec![0xCC; 0x1000];
        let mut put = |address: u64, code: &[u8]| {
            let at = (address - TEXT) as usize;
            memory.resize(memory.len().max(at + code.len()), 0xCC);
            memory[at..at + code.len()].copy_from_slice(code);
        };
        // The start of the runtime: mov byte [ready], 1; ret
        put(TEXT, &reaching(TEXT, &[0xC6, 0x05], RUNTIME_READY, &[1]));
        put(TEXT + 7, &[0xC3]);
        put(RUNTIME_READY, &[0]);
        put(ENTRY, &[0x48, 0x83, 0xEC, 0x28]); // sub rsp, 28h
        // xor r9, r9; xchg r8, rdx
        let swap: &[u8] = &[0x4D, 0x31, 0xC9, 0x49, 0x87, 0xD0];
        for (index, function, prepare) in [(0, FIND, swap), (1, LOAD, &[])] {
            // cmp byte [ready], 0; jne over; hlt
            let mut code = reaching(function, &[0x80, 0x3D], RUNTIME_READY, &[0]);
            code.extend([0x75, 0x01, 0xF4]);
            code.extend(prepare);
            let at = function + code.len() as u64;
            code.extend(reaching(at, &[0xFF, 0x25], imports[index as usize], &[])); // jmp [import]
            put(function, &code);

            // Calls lead to a wrapper, which skips the byte behind them.
            let (wrapper, slot) = (VMP0 + 0x40 * index, VMP0 + 0x80 + 8 * index);
            #[rustfmt::skip]
            let mut code = vec![
                0x50, // push rax
                0x48, 0x8B, 0x44, 0x24, 0x08, // mov rax, [rsp+8]
                0x48, 0x8D, 0x40, 0x01, // lea rax, [rax+1]
                0x48, 0x89, 0x44, 0x24, 0x08, // mov [rsp+8], rax
            ];
            let at = wrapper + code.len() as u64;
            code.extend(reaching(at, &[0x48, 0x8B, 0x05], slot, &[])); // mov rax, [slot]
            code.extend([0x48, 0x87, 0x04, 0x24, 0xC3]); // xchg [rsp], rax; ret
            put(wrapper, &code);
            put(slot, &(base + function).to_le_bytes());
            let call = ENTRY + 4 + 6 * index;
            put(call, &reaching(call, &[0xE8], wrapper, &[]));
        }
        let call = ENTRY + 4 + 6 * 2;
        put(call, &reaching(call, &[0xFF, 0x15], BOUND_SLOT, &[]));
        put(call + 6, &[0x48, 0x83, 0xC4, 0x28, 0xC3]); // add rsp, 28h; ret
        let directory = VMP0 + 0x200;
        put(directory, &hidden_resources(0x0A19_1C93, directory, resources));
        return memory;
    }

    /// The packed file. `slots` are those of its imports.
    fn with_encrypted_resources(resources: &[(&str, &str, u16, &[u8])], slots: [u64; 3]) -> Pe {
        let [protect, find, load] = slots;
        let mut builder = PeBuilder::new(&BIT64);
        builder.packed_section(".text", CODE, &[], VMP0 - TEXT);
        builder.packed_section(".vmp0", CODE, &[], 0x1000);
        let imports = ["VirtualProtect", "FindResourceExW", "LoadResource"];
        builder.imports(true, &[("kernel32.dll", &imports)]);
        let start = builder.next_rva();
        let stored = start + 0x100;
        let memory = restored_sections(builder.image_base, resources, [find, load]);
        let mut code = vec![0xB9]; // mov ecx, size
        code.extend((memory.len() as u32).to_le_bytes());
        for (opcode, target) in [
            (&[0x48, 0x8D, 0x3D][..], TEXT), // lea rdi, [TEXT]
            (&[0x48, 0x8D, 0x35], stored),   // lea rsi, [stored]
            (&[0x48, 0x8B, 0x05], protect),  // mov rax, [VirtualProtect]
        ] {
            code.extend(reaching(start + code.len() as u64, opcode, target, &[]));
        }
        code.extend(REP_MOVSB);
        for (opcode, target) in [
            (&[0x48, 0x89, 0x05][..], BOUND_SLOT), // mov [slot], rax
            (&[0xE8], TEXT),                       // call the start of the runtime
            (&[0xE9], ENTRY),                      // jmp entry
        ] {
            code.extend(reaching(start + code.len() as u64, opcode, target, &[]));
        }
        code.resize((stored - start) as usize, 0xCC);
        code.extend(memory);
        builder.section(".vmp1", CODE, &code);
        builder.entry_rva = start;
        return Pe::parse(builder.build()).unwrap();
    }

    #[test]
    fn encrypted_resources_and_the_calls_for_them_come_back() {
        let resources: [(&str, &str, u16, &[u8]); 2] = [
            ("CONFIG", "MAIN", 0, b"settings"),
            ("#10", "#305", 1033, b"MZ, a payload"),
        ];
        let slots = |pe: &Pe| -> [u64; 3] {
            let slots = import_slots(pe).unwrap();
            let slots: Vec<u64> = slots.iter().map(|(slot, _)| slot).collect();
            return slots.try_into().unwrap();
        };
        let first = with_encrypted_resources(&resources, [0; 3]);
        let input = with_encrypted_resources(&resources, slots(&first));
        let written = unpacked("resources", &BIT64, &input, false);
        written.result.unwrap();
        let output = written.output;
        let entry = output.optional_header.address_of_entry_point;
        assert_eq!(u64::from(entry), ENTRY);
        let names = import_slots(&output).unwrap();
        let import_at = |instruction: u64, opcode: [u8; 2]| {
            let code = output.bytes_at(instruction, 6).unwrap();
            assert_eq!(code[..2], opcode, "at 0x{:x}", instruction);
            let distance = read_u32(code, 2).unwrap() as i32;
            let slot = (instruction + 6).wrapping_add_signed(distance.into());
            return names.get(slot).unwrap().1.to_string();
        };
        let (call, jump) = ([0xFF, 0x15], [0xFF, 0x25]);
        assert_eq!(import_at(ENTRY + 4, call), "FindResourceW");
        assert_eq!(import_at(ENTRY + 10, call), "LoadResource");
        assert_eq!(import_at(ENTRY + 16, call), "VirtualProtect");
        // The functions of the protector lead there too.
        assert_eq!(import_at(FIND, jump), "FindResourceW");
        assert_eq!(import_at(LOAD, jump), "LoadResource");
        assert!(written.metadata.contains("\"unresolved_calls\": []"), "{}", written.metadata);
        for data in [&b"settings"[..], b"MZ, a payload"] {
            assert_eq!(find_all(&output.data, data).len(), 1);
        }
    }

    /// Like `packed`, with the program in the file too. Only its import is
    /// still resolved by the packer.
    fn not_packed(arch: &Arch, base: u64) -> Pe {
        let program = program(arch, base);
        let packed = packed(arch, base, &program);
        let protector = packed.section_data(&packed.sections[2]);
        let sections: [(&[u8], &[u8]); 3] =
            [(b".text", &program), (b".vmp0", &[0xCC]), (b".vmp1", protector)];
        let mut pe = image(arch, base, LOADER as u32, &sections);
        let headers = headers_mut(pe.data_mut()).unwrap();
        let directory = &mut headers.directories[IMAGE_DIRECTORY_ENTRY_IMPORT];
        directory.virtual_address.set(LE, IMPORTS as u32);
        directory.size.set(LE, 40);
        return Pe::parse(pe.take_data()).unwrap();
    }

    /// A file with an encrypted import table, which is read without running it.
    fn with_import_table(arch: &'static Arch) -> Pe {
        const KEY: u32 = 0x1D10_2819;
        let mut builder = PeBuilder::new(arch);
        let slot = builder.section(".data", DATA, &[0xCC; 0x10]);
        let query = xor_text(KEY, "NtQueryInformationProcess");
        let rva = builder.next_rva() + query.len() as u64;
        let table = xor_table(KEY, rva, "KERNEL32.dll", &[("Sleep", slot, 0x1234)]);
        builder.section(".vmp0", DATA, &[query, table].concat());
        builder.imports(true, &[("KERNEL32.dll", &["Beep"])]);
        return Pe::parse(builder.build()).unwrap();
    }

    #[test]
    fn a_file_with_repaired_imports_stays_at_its_base() {
        for (arch, base) in [(&BIT64, 0x1_4000_0000), (&BIT32, 0x40_0000)] {
            for mut pe in [not_packed(arch, base), with_import_table(arch)] {
                let mut headers = headers_mut(pe.data_mut()).unwrap();
                with_optional!(&mut headers.optional, |optional| optional
                    .dll_characteristics
                    .set(LE, IMAGE_DLLCHARACTERISTICS_DYNAMIC_BASE));
                let input = Pe::parse(pe.take_data()).unwrap();
                assert!(input.moves_freely());
                // The new slots and the instructions of 32-bit code hold
                // addresses, and no relocation covers them.
                let written = written("movable", arch, &input, |options| {
                    options.imports_only = true;
                });
                written.result.unwrap();
                assert!(!written.output.moves_freely());
                assert_eq!(written.output.optional_header.image_base, base);
            }
        }
    }

    #[test]
    fn the_output_does_not_ask_for_the_signature_it_lost() {
        let base = 0x1_4000_0000;
        let program = program(&BIT64, base);
        for (mut pe, imports_only) in [
            (packed(&BIT64, base, &program), false),
            (not_packed(&BIT64, base), true),
        ] {
            let mut headers = headers_mut(pe.data_mut()).unwrap();
            with_optional!(&mut headers.optional, |optional| optional
                .dll_characteristics
                .set(LE, IMAGE_DLLCHARACTERISTICS_FORCE_INTEGRITY));
            let input = Pe::parse(pe.take_data()).unwrap();
            let written = written("integrity", &BIT64, &input, |options| {
                options.imports_only = imports_only;
            });
            written.result.unwrap();
            assert_eq!(written.output.optional_header.dll_characteristics, 0);
        }
    }

    #[test]
    fn a_file_that_is_no_program_is_named_as_such() {
        let folder = Folder::new("note");
        let path = folder.join("note.txt");
        fs::write(&path, "text").unwrap();
        assert_eq!(detect_arch(&path).err().unwrap().0, "not a windows executable");
    }
}

#[cfg(test)]
mod report_tests {
    use object::pe::IMAGE_DIRECTORY_ENTRY_IMPORT;

    use super::*;
    use crate::arch::{BIT32, BIT64};
    use crate::guest::{read_ptr, write_ptr};
    use crate::testing::{catalog, engine, options, xor_table, PeBuilder, CODE, DATA};

    /// A process at the unpacked entry of this file. The first section was
    /// packed and the imports of the file are bound.
    fn process(pe: &Pe) -> Engine {
        let arch = for_pe(pe).unwrap();
        let mut uc = engine(arch);
        let base = pe.optional_header.image_base;
        uc.mem_map(base, pe.image_size(), Permission::ALL).unwrap();
        uc.mem_write(base, &pe.mapped_image()).unwrap();
        for (index, (slot, key)) in collect_imports(pe).unwrap().iter().enumerate() {
            let address = arch.emu_module_base + 0x4_0000 + 0x10 * index as u64;
            write_ptr(&mut uc, arch, slot, address).unwrap();
            let tracer = uc.data_mut();
            let module = (key.0.clone(), arch.emu_module_base);
            tracer.process.module_bases.extend([module]);
            let export = (arch.emu_module_base, windows::export_key(&key.1));
            tracer.process.export_lookup.insert(export, address);
            let key = key.clone();
            let handler = None;
            let target = Rc::new(ImportTarget { key, handler });
            tracer.imports.targets.insert(address, target);
        }
        let tracer = uc.data_mut();
        tracer.process.image_start = base;
        tracer.process.image_end = base + pe.image_size();
        for section in &pe.sections {
            let start = base + u64::from(section.virtual_address);
            tracer.discovery.sections.push(Section {
                start,
                end: start + round_up(section.virtual_size.into(), PAGE_SIZE),
                name: section.name_text(),
                raw_size: section.size_of_raw_data.into(),
                raw_offset: section.pointer_to_raw_data.into(),
                virtual_size: section.virtual_size.into(),
            });
        }
        let packed = &tracer.discovery.sections[0];
        let range = (packed.start, packed.end, packed.name.clone());
        tracer.unpack.written_pages.insert(range.0 / PAGE_SIZE);
        tracer.discovery.packed_ranges.push(range);
        return uc;
    }

    /// Stores the address of an import like the program did before its entry.
    fn store_import(uc: &mut Engine, slot: u64, import: u64) {
        let arch = uc.data().arch;
        let address = read_ptr(uc, arch, import).unwrap();
        write_ptr(uc, arch, slot, address).unwrap();
        let writes = &mut uc.data_mut().unpack.resolved_import_writes;
        writes.insert(slot, address);
    }

    /// Runs the rebuild for a full unpack and parses what it would write.
    fn rebuilt(uc: &Engine, pe: &Pe, report: &ImportReport) -> Pe {
        let (input, output) = (Path::new("input.exe"), Path::new("output.exe"));
        let options = options(uc.data().arch, input, output);
        let dump = Dump::new(uc, pe, options.arch, report.image_base).unwrap();
        let repaired = repair_imports(uc, &dump, report);
        assert!(repaired.failure.is_none());
        let mut result = complete(uc, pe, repaired.pe, &repaired.reconstruction, &options);
        return Pe::parse(result.take_data()).unwrap();
    }

    fn found(records: &[ImportRecord]) -> Vec<(u64, String)> {
        return records
            .iter()
            .map(|record| (record.slot_rva, record.symbol.to_string()))
            .collect();
    }

    #[test]
    fn overwritten_import_pointers_are_left_out() {
        for arch in [&BIT64, &BIT32] {
            let mut builder = PeBuilder::new(arch);
            builder.packed_section(".data", DATA, &[], 0x1000);
            builder.imports(true, &[("kernel32.dll", &["Sleep", "Beep"])]);
            let pe = Pe::parse(builder.build()).unwrap();
            let mut uc = process(&pe);
            let imports = collect_imports(&pe).unwrap();
            let bound: Vec<u64> = imports.iter().map(|(slot, _)| slot).collect();
            let data = pe.optional_header.image_base + 0x1000;
            for slot in [data, data + 0x100, data + 0x200] {
                store_import(&mut uc, slot, bound[0]);
            }
            write_ptr(&mut uc, arch, data + 0x100, 0).unwrap();
            let other = read_ptr(&uc, arch, bound[1]).unwrap();
            write_ptr(&mut uc, arch, data + 0x200, other).unwrap();
            let report = import_report(&uc, &imports).unwrap();
            let live = vec![(0x1000, "Sleep".to_string())];
            assert_eq!(found(&report.resolved_imports), live);
            let replaced = vec![(0x1200, "Beep".to_string())];
            assert_eq!(found(&report.recovered_iat), replaced);
        }
    }

    #[test]
    fn overwritten_encoded_slots_are_left_out() {
        const KEY: u32 = 0x1D10_2819;
        for arch in [&BIT64, &BIT32] {
            let mut builder = PeBuilder::new(arch);
            let slots = builder.packed_section(".data", DATA, &[], 0x1000);
            let rows = [("Sleep", slots, 0x1234), ("Beep", slots + 8, -0x77)];
            let table = xor_table(KEY, builder.next_rva(), "KERNEL32.dll", &rows);
            builder.section(".vmp0", DATA, &table);
            builder.imports(true, &[("kernel32.dll", &["Sleep", "Beep"])]);
            let pe = Pe::parse(builder.build()).unwrap();
            let mut uc = process(&pe);
            let imports = collect_imports(&pe).unwrap();
            let tracer = uc.data_mut();
            tracer.catalog = Rc::new(catalog(arch, &[("kernel32.dll", &["Sleep", "Beep"])]));
            tracer.discovery.encoded_string_keys = vec![KEY];
            let module = arch.emu_module_base;
            for ordinal in 1..=2 {
                let address = module + 0x4_0000 + 0x10 * (ordinal - 1);
                let export = (module, windows::ExportKey::Ordinal(ordinal));
                tracer.process.export_lookup.insert(export, address);
            }
            let base = pe.optional_header.image_base;
            let stored = arch.sub_key(module + 0x4_0000, 0x1234);
            write_ptr(&mut uc, arch, base + slots, stored).unwrap();
            write_ptr(&mut uc, arch, base + slots + 8, 0x5555).unwrap();
            let report = import_report(&uc, &imports).unwrap();
            let encoded: Vec<_> = report
                .encoded_imports
                .iter()
                .map(|record| (record.slot_rva, record.symbol.to_string()))
                .collect();
            assert_eq!(encoded, [(slots, "Sleep".to_string())]);
        }
    }

    #[test]
    fn a_bound_payload_without_lookup_tables_keeps_its_imports() {
        for arch in [&BIT64, &BIT32] {
            let mut builder = PeBuilder::new(arch);
            // The addresses of the functions end like addresses in the image.
            builder.packed_section(".text", CODE, &[], 0x3_F000);
            let system: (&str, &[&str]) = ("kernel32.dll", &["Sleep", "Beep"]);
            builder.imports(false, &[system, ("user32.dll", &["#7"])]);
            let file = Pe::parse(builder.build()).unwrap();
            let bound: Vec<_> = collect_imports(&file)
                .unwrap()
                .iter()
                .map(|(slot, _)| slot)
                .collect();
            let mut uc = process(&file);
            let base = file.optional_header.image_base;
            let image = uc.mem_read_as_vec(base, file.image_size() as usize);
            let payload = Pe::from_memory_image(image.unwrap(), base).unwrap();
            let imports = collect_imports(&payload).unwrap();
            assert!(imports.is_empty());
            let report = import_report(&uc, &imports).unwrap();
            let names = ["Sleep", "Beep", "ordinal_7"];
            let expected: Vec<_> = bound
                .iter()
                .zip(names)
                .map(|(slot, name)| (slot - base, name.to_string()))
                .collect();
            assert_eq!(found(&report.resolved_imports), expected);
            let dumped = dump_pe(|address, buffer| Ok(uc.mem_read(address, buffer)?), base);
            let (rebuilt, _) = reconstruct_imports(
                backend_for(arch),
                dumped.unwrap(),
                &report,
                &[(0x1000, 0x2000)],
                None,
            )
            .unwrap();
            assert_eq!(collect_imports(&rebuilt).unwrap().len(), 3);

            // An address nobody knows does not take the others with it.
            write_ptr(&mut uc, arch, bound[0], 0x1234).unwrap();
            let report = import_report(&uc, &imports).unwrap();
            assert_eq!(found(&report.resolved_imports), expected[1..]);
        }
    }

    #[test]
    fn data_behind_the_sections_is_kept() {
        for arch in [&BIT64, &BIT32] {
            let mut builder = PeBuilder::new(arch);
            builder.packed_section(".text", CODE, &[], 0x1000);
            let slot = builder.section(".data", DATA, &[0; 0x10]);
            builder.imports(true, &[("kernel32.dll", &["Sleep"])]);
            let mut file = builder.build();
            file.extend_from_slice(b"an archive");
            let pe = Pe::parse(file).unwrap();
            let mut uc = process(&pe);
            let base = pe.optional_header.image_base;
            let imports = collect_imports(&pe).unwrap();
            let bound = imports.iter().next().unwrap().0;
            store_import(&mut uc, base + slot, bound);
            let report = import_report(&uc, &imports).unwrap();
            let output = rebuilt(&uc, &pe, &report);
            assert_eq!(output.overlay(), b"an archive");

            // What follows a loader is not part of the payload it mapped.
            let image = uc.mem_read_as_vec(base, pe.image_size() as usize);
            let mapped = Pe::from_memory_image(image.unwrap(), base).unwrap();
            let output = rebuilt(&uc, &mapped, &report);
            assert!(output.overlay().is_empty());
        }
    }

    #[test]
    fn a_packer_that_wipes_its_import_directory_does_not_hide_the_imports() {
        for arch in [&BIT64, &BIT32] {
            for lookups in [true, false] {
                let mut builder = PeBuilder::new(arch);
                builder.packed_section(".text", CODE, &[], 0x1000);
                let slot = builder.section(".data", DATA, &[0; 0x10]);
                builder.imports(lookups, &[("kernel32.dll", &["Sleep", "Beep"])]);
                let pe = Pe::parse(builder.build()).unwrap();
                let mut uc = process(&pe);
                let imports = collect_imports(&pe).unwrap();
                let base = pe.optional_header.image_base;
                store_import(&mut uc, base + slot, imports.iter().next().unwrap().0);
                let directory = pe.directory(IMAGE_DIRECTORY_ENTRY_IMPORT).unwrap();
                let address = base + u64::from(directory.virtual_address);
                uc.mem_write(address, &vec![0; directory.size as usize]).unwrap();
                let report = import_report(&uc, &imports).unwrap();
                let output = rebuilt(&uc, &pe, &report);
                let slots = collect_imports(&output).unwrap();
                let names: Vec<_> = slots.iter().map(|(_, key)| key.1.to_string()).collect();
                assert_eq!(names, ["Sleep", "Beep"], "with lookup tables: {}", lookups);
            }
        }
    }

    #[test]
    fn blocks_that_only_another_block_refers_to_are_kept() {
        for arch in [&BIT64, &BIT32] {
            let mut builder = PeBuilder::new(arch);
            builder.packed_section(".text", CODE, &[], 0x1000);
            let slot = builder.section(".data", DATA, &[0; 0x10]);
            let pe = Pe::parse(builder.build()).unwrap();
            let mut uc = process(&pe);
            let base = pe.optional_header.image_base;
            map_image_heap(&mut uc, base + pe.image_size()).unwrap();
            let [first, second, third] =
                [0x18, 0x21, 0x10].map(|size| heap_allocate(&mut uc, size).unwrap());
            write_ptr(&mut uc, arch, base + slot, first).unwrap();
            write_ptr(&mut uc, arch, first, second).unwrap();
            write_ptr(&mut uc, arch, second + arch.ptr, third).unwrap();
            uc.mem_write(third, b"the last block").unwrap();
            let dumped = dump(&uc, &pe, arch, base).unwrap();
            let content = dumped.bytes_at(third - base, 14).unwrap();
            assert_eq!(content, b"the last block");
        }
    }

    #[test]
    fn a_file_without_lookup_tables_keeps_its_imports() {
        for (arch, with_heap) in [
            (&BIT64, false),
            (&BIT64, true),
            (&BIT32, false),
            (&BIT32, true),
        ] {
            let mut builder = PeBuilder::new(arch);
            builder.packed_section(".text", CODE, &[], 0x1000);
            let slot = builder.section(".data", DATA, &[0; 0x10]);
            let system: (&str, &[&str]) = ("KERNEL32.dll", &["Sleep", "Beep"]);
            builder.imports(false, &[system, ("USER32.dll", &["#7"])]);
            let pe = Pe::parse(builder.build()).unwrap();
            let mut uc = process(&pe);
            let imports = collect_imports(&pe).unwrap();
            let bound = imports.iter().next().unwrap().0;
            let base = pe.optional_header.image_base;
            store_import(&mut uc, base + slot, bound);
            if with_heap {
                // The lookup tables come into a section behind the heap then.
                map_image_heap(&mut uc, base + pe.image_size()).unwrap();
                let block = heap_allocate(&mut uc, 0x20).unwrap();
                write_ptr(&mut uc, arch, base + slot + 8, block).unwrap();
            }
            let report = import_report(&uc, &imports).unwrap();
            let output = rebuilt(&uc, &pe, &report);
            let names: Vec<_> = collect_imports(&output)
                .unwrap()
                .iter()
                .map(|(_, key)| format!("{}!{}", key.0, key.1))
                .collect();
            let expected = [
                "kernel32.dll!Sleep",
                "kernel32.dll!Beep",
                "user32.dll!ordinal_7",
            ];
            assert_eq!(names, expected);
        }
    }
}

#[cfg(test)]
mod payload_tests {
    use super::*;
    use crate::arch::{BIT32, BIT64};
    use crate::testing::{self, call, place};
    use crate::windows::testing::{catalog, imports, listed_modules, Image, Part};

    const TEXT: u32 = 0x1000;
    const IMPORTS: u32 = 0x2000;
    const PAYLOAD: u32 = 0x3000;

    /// A packed image. Its stub, at 0x3000, writes a return instruction to the
    /// empty code section and jumps there, which is where unpacking ends.
    fn payload(arch: &Arch) -> Pe {
        let code: &[u8] = if arch.bits == 64 {
            // lea rax, [rip - 0x2007]; mov byte ptr [rax], 0xC3; jmp rax
            &[
                0x48, 0x8D, 0x05, 0xF9, 0xDF, 0xFF, 0xFF, 0xC6, 0x00, 0xC3, 0xFF, 0xE0,
            ]
        } else {
            // call $+5; pop eax; sub eax, 0x2005; mov byte ptr [eax], 0xC3; jmp eax
            &[
                0xE8, 0, 0, 0, 0, 0x58, 0x2D, 0x05, 0x20, 0, 0, 0xC6, 0x00, 0xC3, 0xFF, 0xE0,
            ]
        };
        let file = Image {
            arch,
            base: 0x1000_0000,
            entry: 0x3000,
            dll: false,
            parts: vec![
                Part {
                    size: 0x1800,
                    ..Part::code(".text", Vec::new())
                },
                Part::code(".vmp0", code.to_vec()),
            ],
            directories: Vec::new(),
        };
        return Pe::load(file.build()).unwrap();
    }

    struct Loader<'a> {
        arch: &'a Arch,
        base: u64,
        code: Vec<u8>,
    }

    impl Loader<'_> {
        fn emit(&mut self, bytes: &[u8]) {
            self.code.extend_from_slice(bytes);
        }

        /// An instruction that ends with a reference to `rva`.
        fn emit_reference(&mut self, opcode: &[u8], rva: u32) {
            self.emit(opcode);
            let next = TEXT + self.code.len() as u32 + 4;
            let operand = if self.arch.bits == 64 {
                rva.wrapping_sub(next)
            } else {
                self.base as u32 + rva
            };
            self.emit(&operand.to_le_bytes());
        }

        /// Calls `VirtualAlloc` without an address.
        fn emit_allocation(&mut self, size: u32) {
            let (size, protection) = (size.to_le_bytes(), 0x40);
            if self.arch.bits == 64 {
                self.emit(&[0x33, 0xC9, 0xBA]);
                self.emit(&size);
                self.emit(&[0x41, 0xB8, 0, 0x30, 0, 0, 0x41, 0xB9, protection, 0, 0, 0]);
            } else {
                self.emit(&[0x6A, protection, 0x68, 0, 0x30, 0, 0, 0x68]);
                self.emit(&size);
                self.emit(&[0x6A, 0]);
            }
            self.emit_reference(&[0xFF, 0x15], IMPORTS);
        }
    }

    /// A program that allocates a buffer, copies `payload` into a second block,
    /// allocates a third one and jumps to the entry point of the payload. The
    /// second block is `spare` bytes larger than it has to be.
    fn loader(arch: &Arch, payload: &Pe, spare: u32) -> Pe {
        let base = 0x40_0000;
        let image = payload.mapped_image();
        let length = (image.len() as u32).to_le_bytes();
        let mut loader = Loader {
            arch,
            base,
            code: Vec::new(),
        };
        let wide: &[u8] = if arch.bits == 64 { &[0x48] } else { &[] };
        if arch.bits == 64 {
            loader.emit(&[0x48, 0x83, 0xEC, 0x28]);
        }
        loader.emit_allocation(0x2E37);
        loader.emit_allocation(image.len() as u32 + spare);
        // mov rbx, rax; mov rdi, rax
        loader.emit(&[wide, &[0x89, 0xC3], wide, &[0x89, 0xC7]].concat());
        if arch.bits == 64 {
            loader.emit_reference(&[0x48, 0x8D, 0x35], PAYLOAD);
        } else {
            loader.emit_reference(&[0xBE], PAYLOAD);
        }
        // mov ecx, length; rep movsb
        loader.emit(&[&[0xB9], length.as_slice(), &[0xF3, 0xA4]].concat());
        loader.emit_allocation(0x1000);
        // lea rax, [rbx + entry]; jmp rax
        let entry = payload.optional_header.address_of_entry_point;
        loader.emit(&[wide, &[0x8D, 0x83], &entry.to_le_bytes()].concat());
        if arch.bits == 64 {
            loader.emit(&[0x48, 0x83, 0xC4, 0x28]);
        }
        loader.emit(&[0xFF, 0xE0]);
        let (table, directory) = imports(arch, IMPORTS, "kernel32.dll", &["VirtualAlloc"]);
        let file = Image {
            arch,
            base,
            entry: TEXT,
            dll: false,
            parts: vec![
                Part::code(".text", loader.code),
                Part::data(".idata", table),
                Part::data(".data", image),
            ],
            directories: vec![directory],
        };
        return Pe::load(file.build()).unwrap();
    }

    fn options(arch: &'static Arch, single_step: bool) -> Options<'static> {
        let input = Path::new("C:\\files\\loader.exe");
        return Options {
            single_step,
            ..testing::options(arch, input, Path::new(""))
        };
    }

    #[test]
    fn a_module_loaded_later_joins_the_lists() {
        for arch in [&BIT64, &BIT32] {
            let mut catalog = catalog(arch, &["VirtualAlloc"]);
            let exports = catalog.modules["kernel32.dll"].clone();
            catalog.modules.insert("ws2_32.dll".to_string(), exports);
            let catalog = Rc::new(catalog);
            let input = loader(arch, &payload(arch), 0);
            let slots = collect_imports(&input).unwrap();
            let options = options(arch, false);
            let started = start(&options, &input, &input.data, &catalog, "loader.exe", &slots);
            let (mut uc, _) = started.unwrap();
            let name = place(&mut uc, b"WS2_32.dll\0");
            let base = call(&mut uc, "loadlibrarya", &[name]).unwrap();
            for list in 0..3 {
                let modules = listed_modules(&uc, arch, list);
                let path = "C:\\Windows\\System32\\ws2_32.dll".to_string();
                let expected = ("ws2_32.dll".to_string(), base, path);
                assert_eq!(modules.last(), Some(&expected));
                assert_eq!(modules.len(), if list == 2 { 5 } else { 6 });
            }
            assert_eq!(call(&mut uc, "loadlibrarya", &[name]), Some(base));
            assert_eq!(listed_modules(&uc, arch, 0).len(), 6);
        }
    }

    #[test]
    fn a_payload_in_a_view_is_followed() {
        for arch in [&BIT64, &BIT32] {
            let payload = payload(arch);
            let input = loader(arch, &payload, 0);
            let catalog = Rc::new(catalog(arch, &["VirtualAlloc"]));
            let slots = collect_imports(&input).unwrap();
            let options = options(arch, false);
            let (mut uc, _) = start(&options, &input, &input.data, &catalog, "loader.exe", &slots).unwrap();

            let image = payload.mapped_image();
            let length = place(&mut uc, &(image.len() as u64).to_le_bytes());
            let [handle, base, size] = [0; 3].map(|_| place(&mut uc, &[0; 8]));
            let create = [handle, 0xF001F, 0, length, 0x40, 0x800_0000, 0];
            assert_eq!(call(&mut uc, "ntcreatesection", &create), Some(0));
            let section = guest::read_ptr(&uc, arch, handle).unwrap();
            let map = [section, arch.mask, base, 0, 0, 0, size, 2, 0, 0x40];
            assert_eq!(call(&mut uc, "ntmapviewofsection", &map), Some(0));
            let base = guest::read_ptr(&uc, arch, base).unwrap();
            uc.mem_write(base, &image).unwrap();

            // The loader becomes mov rax, entry; jmp rax.
            let entry = base + u64::from(payload.optional_header.address_of_entry_point);
            let wide: &[u8] = if arch.bits == 64 { &[0x48] } else { &[] };
            let target = &entry.to_le_bytes()[..arch.ptr_len()];
            let code = [wide, &[0xB8], target, &[0xFF, 0xE0]].concat();
            let loader_entry = windows::entry_point(&input);
            uc.mem_write(loader_entry, &code).unwrap();
            assert_eq!(emulate(&mut uc, loader_entry, false).unwrap(), None);
            let image = mapped_image(&uc).unwrap().expect("the payload was not found");
            assert_eq!(image.optional_header.image_base, base);

            enter_mapped_image(&mut uc, &image, entry).unwrap();
            assert_eq!(emulate(&mut uc, entry, false).unwrap(), None);
            let stop = uc.data().stop_reason().unwrap();
            assert_eq!(stop.kind, EventKind::EmulationReachedUnpackedEntry);
        }
    }

    #[test]
    fn a_payload_is_followed_after_its_callbacks_ran() {
        for arch in [&BIT64, &BIT32] {
            for single_step in [false, true] {
                let payload = payload(arch);
                let input = loader(arch, &payload, 0);
                let catalog = Rc::new(catalog(arch, &["VirtualAlloc"]));
                let slots = collect_imports(&input).unwrap();
                let options = options(arch, single_step);
                let (mut uc, _) = start(&options, &input, &input.data, &catalog, "loader.exe", &slots).unwrap();
                let image = payload.mapped_image();
                let request = [0, image.len() as u64, 0x3000, 0x40];
                let base = call(&mut uc, "virtualalloc", &request).unwrap();
                uc.mem_write(base, &image).unwrap();

                // The loader calls a function next to the entry point first,
                // as one does that runs the callbacks for thread local data.
                let entry = base + u64::from(payload.optional_header.address_of_entry_point);
                let callback = entry + 0x100;
                uc.mem_write(callback, &[0xC3]).unwrap();
                let wide: &[u8] = if arch.bits == 64 { &[0x48] } else { &[] };
                let mut code = Vec::new();
                for (target, operation) in [(callback, 0xD0), (entry, 0xE0)] {
                    // mov rax, target; call rax or jmp rax
                    code.extend([wide, &[0xB8], &target.to_le_bytes()[..arch.ptr_len()]].concat());
                    code.extend([0xFF, operation]);
                }
                let loader_entry = windows::entry_point(&input);
                uc.mem_write(loader_entry, &code).unwrap();
                assert_eq!(emulate(&mut uc, loader_entry, single_step).unwrap(), None);
                let found = mapped_image(&uc).unwrap().expect("the payload was not found");
                assert_eq!(found.optional_header.image_base, base);
            }
        }
    }

    #[test]
    fn a_payload_can_take_the_place_of_code_that_ran_before() {
        for arch in [&BIT64, &BIT32] {
            for single_step in [false, true] {
                let payload = payload(arch);
                let input = loader(arch, &payload, 0);
                let catalog = Rc::new(catalog(arch, &["VirtualAlloc"]));
                let slots = collect_imports(&input).unwrap();
                let options = options(arch, single_step);
                let (mut uc, _) = start(&options, &input, &input.data, &catalog, "loader.exe", &slots).unwrap();
                let stack_pointer = uc.reg_read(arch.sp).unwrap();
                let image = payload.mapped_image();
                let request = [0, image.len() as u64, 0x3000, 0x40];

                // A first stage only returns, and its block is freed.
                let first = call(&mut uc, "virtualalloc", &request).unwrap();
                uc.mem_write(first, &[0xC3]).unwrap();
                assert_eq!(emulate(&mut uc, first, single_step).unwrap(), None);
                assert_eq!(uc.data().unpack.followed.len(), 1);
                assert_eq!(call(&mut uc, "virtualfree", &[first, 0, 0x8000]), Some(1));

                let base = call(&mut uc, "virtualalloc", &request).unwrap();
                assert_eq!(base, first);
                uc.mem_write(base, &image).unwrap();
                uc.reg_write(arch.sp, stack_pointer).unwrap();
                uc.data_mut().unpack.stop_reason = None;
                let entry = base + u64::from(payload.optional_header.address_of_entry_point);
                assert_eq!(emulate(&mut uc, entry, single_step).unwrap(), None);
                assert!(mapped_image(&uc).unwrap().is_some(), "the payload was not found");
            }
        }
    }

    #[test]
    fn a_small_payload_is_followed_into_the_block_it_is_mapped_in() {
        for arch in [&BIT64, &BIT32] {
            let payload = payload(arch);
            let catalog = Rc::new(catalog(arch, &["VirtualAlloc"]));
            for (single_step, spare) in [(false, 0), (true, 0), (false, 0x5000)] {
                let input = loader(arch, &payload, spare);
                let options = options(arch, single_step);
                let outcome = emulate_to_entry(&options, &input, &input.data, &catalog)
                    .unwrap_or_else(|failure| panic!("{} bit: {}", arch.bits, failure));
                let Outcome::Unpacked(emulation) = outcome else {
                    panic!("{} bit: the payload was taken for a plain one", arch.bits);
                };
                let mut uc = emulation.uc;
                let mapped = emulation.mapped.expect("the payload was not followed");
                assert_eq!(emulation.image_start, mapped.optional_header.image_base);
                assert_eq!(emulation.image_start % 0x1_0000, 0);
                // The heap of the unpacked image has to follow it without a
                // gap, or what it keeps there cannot be written to the output.
                let end = emulation.image_start + payload.image_size();
                let block_end = end + u64::from(spare);
                let heap = uc.data().process.image_heap;
                assert_eq!(heap, (end, block_end + arch.emu_heap_size));
                assert_eq!(place(&mut uc, &[1; 0x20]), block_end);
                assert!(uc.mem_read_as_vec(heap.0, (heap.1 - heap.0) as usize).is_ok());
            }
        }
    }
}
