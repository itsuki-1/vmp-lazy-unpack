pub mod bit32;
pub mod bit64;
pub mod blocks;
pub mod entry;
pub mod extensions;
pub mod loader;
pub mod page_trap;
pub mod runtime;
pub mod single_step;
pub mod stand_ins;
#[cfg(test)]
pub mod testing;
pub mod traps;
pub mod writes;

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use std::time::{Duration, Instant};

use x86rc_emu::{Context, Permission, Register};

use crate::api::startup::Runtime;
use crate::api::{self, Handler};
use crate::arch::Arch;
use crate::binary::write_u32;
use crate::catalog::Catalog;
use crate::diagnostics::Diagnostics;
use crate::error::{error, Error, Result};
use crate::imports::bit64::arx::ArxImportDecoder;
use crate::imports::{ImportTarget, Symbol, Targets};
use crate::report::{Event, EventKind, Object};
use crate::tracer::extensions::FLOAT_CONTROL;
use crate::windows::bit32::wow64::Bit32Modules;
use crate::windows::bit64::process::Bit64Modules;
use crate::windows::files::FileModel;
use crate::windows::memory::VirtualMemory;
use crate::windows::{
    add_export_symbols, handler_key, map_emu_module, round_up, system_module, EmuModules,
    ExportKey, LoaderData, NTDLL, PAGE_SIZE,
};

pub type Engine = x86rc_emu::Engine<Tracer>;

pub const HEAP_ALIGNMENT: u64 = 0x10;

pub struct Section {
    pub start: u64,
    pub end: u64,
    pub name: String,
    pub raw_size: u64,
    pub raw_offset: u64,
    pub virtual_size: u64,
}

#[derive(Default)]
pub struct Discovery {
    pub entry_address: u64,
    /// The image is entered in its own code section, so it is a loader, and the
    /// image to unpack is in one of the blocks it allocates.
    pub loader: bool,
    pub sections: Vec<Section>,
    pub packed_ranges: Vec<(u64, u64, String)>,
    pub loader_exit_ranges: Vec<(u64, u64, String)>,
    /// The packed section the protector appended for its own code.
    pub protector_code: Option<(u64, u64)>,
    pub stack_copy_candidates: HashSet<u64>,
    pub encoded_string_keys: Vec<u32>,
}

fn range_at(ranges: &[(u64, u64, String)], address: u64) -> Option<&(u64, u64, String)> {
    return ranges
        .iter()
        .find(|(start, end, _)| *start <= address && address < *end);
}

impl Discovery {
    pub fn packed_range(&self, address: u64) -> Option<&(u64, u64, String)> {
        return range_at(&self.packed_ranges, address);
    }

    pub fn loader_exit_range(&self, address: u64) -> Option<&(u64, u64, String)> {
        return range_at(&self.loader_exit_ranges, address);
    }
}

#[derive(Default)]
pub struct KnownExports {
    pub fast_call: Option<u64>,
    pub fast_return: Option<u64>,
    pub wow64_transition: Option<u64>,
    pub rtl_unwind: HashSet<u64>,
    pub rtl_unwind_ex: HashSet<u64>,
}

impl KnownExports {
    pub fn new(
        module_bases: &BTreeMap<String, u64>,
        export_lookup: &HashMap<(u64, ExportKey), u64>,
    ) -> KnownExports {
        let ntdll = module_bases.get(NTDLL).copied();
        let find = |name: &str| {
            ntdll.and_then(|base| {
                export_lookup
                    .get(&(base, ExportKey::Name(name.to_string())))
                    .copied()
            })
        };
        let in_any_module = |name: &str| {
            export_lookup
                .iter()
                .filter(|((_, key), _)| matches!(key, ExportKey::Name(export) if export == name))
                .map(|(_, address)| *address)
                .collect()
        };
        return KnownExports {
            fast_call: find("KiFastSystemCall"),
            fast_return: find("KiFastSystemCallRet"),
            wow64_transition: find("Wow64Transition"),
            rtl_unwind: in_any_module("RtlUnwind"),
            rtl_unwind_ex: in_any_module("RtlUnwindEx"),
        };
    }
}

pub struct Process {
    pub image_start: u64,
    pub image_end: u64,
    pub module_bases: BTreeMap<String, u64>,
    pub module_paths: HashMap<u64, String>,
    pub loader_data: LoaderData,
    pub export_lookup: HashMap<(u64, ExportKey), u64>,
    pub known: KnownExports,
    pub files: FileModel,
    pub last_error: u64,
    /// What the last message box said, until something ends the emulation.
    pub dialog_text: Option<String>,
    pub thread_hidden_from_debugger: bool,
    pub float_control: u64,
    pub system_affinity_mask: u64,
    pub process_affinity_mask: u64,
    pub thread_affinity_mask: u64,
    /// The heap behind the image and how far it is used. The process heap takes
    /// over what does not fit, and it stays in use when a new image is entered.
    pub image_heap: (u64, u64),
    pub image_heap_cursor: u64,
    pub process_heap_cursor: u64,
    pub heap_allocations: HashMap<u64, u64>,
    /// Freed blocks by size. They stay readable until the heap is full, since
    /// a dump may refer to them.
    pub free_blocks: BTreeMap<u64, BTreeSet<u64>>,
    pub local_allocations: HashSet<u64>,
    pub runtime: Runtime,
}

impl Process {
    pub fn new(arch: &Arch) -> Process {
        return Process {
            image_start: 0,
            image_end: 0,
            module_bases: BTreeMap::new(),
            module_paths: HashMap::new(),
            loader_data: LoaderData::default(),
            export_lookup: HashMap::new(),
            known: KnownExports::default(),
            files: FileModel::new(arch.file_view_base),
            last_error: 0,
            dialog_text: None,
            thread_hidden_from_debugger: false,
            float_control: FLOAT_CONTROL,
            system_affinity_mask: 1,
            process_affinity_mask: 1,
            thread_affinity_mask: 1,
            image_heap: (0, 0),
            image_heap_cursor: 0,
            process_heap_cursor: arch.emu_heap_base + PAGE_SIZE,
            heap_allocations: HashMap::new(),
            free_blocks: BTreeMap::new(),
            local_allocations: HashSet::new(),
            runtime: Runtime::default(),
        };
    }
}

#[derive(Default)]
pub struct Unpack {
    pub written_pages: HashSet<u64>,
    pub resolved_import_writes: BTreeMap<u64, u64>,
    pub ordinary_blocks: HashSet<u64>,
    /// Memory outside the image whose code may run, see `loader`.
    pub followed: Vec<(u64, u64)>,
    /// Entry points of images in that memory, which still end the run.
    pub image_entries: Vec<u64>,
    pub stop_reason: Option<usize>,
}

pub struct Syscall {
    pub names: Vec<String>,
    pub handler: Option<Handler>,
}

#[derive(Default)]
pub struct ImportCapture {
    pub targets: Targets,
    pub syscall_catalog: HashMap<u64, Rc<Syscall>>,
    pub arx: Option<ArxImportDecoder>,
}

/// The time a run may still take. A look at it counts what has passed since the
/// last one, but no more than one step. So a computer that stands still for a
/// while does not end the run.
pub struct TimeLimit {
    left: Duration,
    last_look: Instant,
}

impl TimeLimit {
    const STEP: Duration = Duration::from_millis(500);

    pub fn new(left: Duration) -> TimeLimit {
        return TimeLimit {
            left,
            last_look: Instant::now(),
        };
    }

    /// How long the emulator may run on before the next look. This is zero
    /// when the time is up.
    pub fn next_step(&mut self) -> Duration {
        let now = Instant::now();
        let passed = now.duration_since(self.last_look).min(TimeLimit::STEP);
        self.last_look = now;
        self.left = self.left.saturating_sub(passed);
        return self.left.min(TimeLimit::STEP);
    }
}

#[derive(Default)]
pub struct Trace {
    pub events: Vec<Event>,
    pub blocks: u64,
    pub timestamp: u64,
    pub step_area_mapped: bool,
    pub time_limit: Option<TimeLimit>,
    /// Without this only the last event stays in memory. That is the one the
    /// tool asks for, and a guest can cause millions.
    pub keep_events: bool,
    pub diagnostics: Option<Diagnostics>,
}

pub enum Platform {
    Bit32(bit32::State),
    Bit64(bit64::State),
}

pub struct Tracer {
    pub arch: &'static Arch,
    pub catalog: Rc<Catalog>,
    pub discovery: Discovery,
    pub process: Process,
    pub unpack: Unpack,
    pub imports: ImportCapture,
    pub trace: Trace,
    /// The dump is taken and the entry point of the program looked for.
    pub entry_search: bool,
    pub inquiry: Option<stand_ins::Inquiry>,
    pub platform: Platform,
    pub failure: Option<Error>,
}

impl Tracer {
    pub fn new(
        arch: &'static Arch,
        catalog: Rc<Catalog>,
        diagnostics: Option<Diagnostics>,
    ) -> Tracer {
        let platform = if arch.bits == 32 {
            Platform::Bit32(bit32::State::default())
        } else {
            Platform::Bit64(bit64::State::default())
        };
        return Tracer {
            arch,
            catalog,
            discovery: Discovery::default(),
            process: Process::new(arch),
            unpack: Unpack::default(),
            imports: ImportCapture::default(),
            trace: Trace {
                diagnostics,
                ..Trace::default()
            },
            entry_search: false,
            inquiry: None,
            platform,
            failure: None,
        };
    }

    /// Whether the image is dumped already, and the process only runs on to
    /// learn more about it.
    pub fn is_dumped(&self) -> bool {
        return self.entry_search || self.inquiry.is_some();
    }

    pub fn in_module(&self, address: u64) -> bool {
        return self.process.image_start <= address && address < self.process.image_end;
    }

    pub fn image_range(&self) -> (u64, u64) {
        return (self.process.image_start, self.process.image_end);
    }

    /// The private blocks and pagefile views of the process.
    pub fn memory(&self) -> &VirtualMemory {
        return match &self.platform {
            Platform::Bit32(state) => &state.virtual_memory,
            Platform::Bit64(state) => &state.virtual_memory,
        };
    }

    pub fn memory_mut(&mut self) -> &mut VirtualMemory {
        return match &mut self.platform {
            Platform::Bit32(state) => &mut state.virtual_memory,
            Platform::Bit64(state) => &mut state.virtual_memory,
        };
    }

    /// Base and size of the block or view holding `address`.
    pub fn allocation_at(&self, address: u64) -> Option<(u64, u64)> {
        return self
            .memory()
            .allocation(address)
            .map(|(base, allocation)| (base, allocation.size));
    }

    pub fn stopped(&self) -> bool {
        return self.unpack.stop_reason.is_some();
    }

    pub fn restored_pages(&self, dirty: &[u64]) -> BTreeSet<u64> {
        let ranges = &self.discovery.packed_ranges;
        let packed = |page: &u64| {
            ranges
                .iter()
                .any(|&(start, end, _)| start < (page + 1) * PAGE_SIZE && page * PAGE_SIZE < end)
        };
        return dirty
            .iter()
            .map(|address| address / PAGE_SIZE)
            .filter(packed)
            .chain(self.unpack.written_pages.iter().copied())
            .collect();
    }

    pub fn restored_ranges(&self, dirty: &[u64]) -> Vec<(u64, u64)> {
        let mut ranges: Vec<(u64, u64)> = self
            .restored_pages(dirty)
            .into_iter()
            .flat_map(|page| {
                self.discovery
                    .packed_ranges
                    .iter()
                    .map(move |&(start, end, _)| {
                        (start.max(page * PAGE_SIZE), end.min((page + 1) * PAGE_SIZE))
                    })
            })
            .filter(|(left, right)| left < right)
            .collect();
        ranges.sort_unstable();
        let mut merged: Vec<(u64, u64)> = Vec::new();
        for (start, end) in ranges {
            match merged.last_mut() {
                Some(last) if start <= last.1 => last.1 = last.1.max(end),
                _ => merged.push((start, end)),
            }
        }
        let base = self.process.image_start;
        return merged
            .into_iter()
            .map(|(start, end)| (start - base, end - base))
            .collect();
    }

    pub fn stop_reason(&self) -> Option<&Event> {
        return self
            .unpack
            .stop_reason
            .and_then(|index| self.trace.events.get(index));
    }

    pub fn fail(&mut self, failure: Error) {
        if self.failure.is_none() {
            self.failure = Some(failure);
        }
    }
}

pub fn fail<E: Into<Error>>(uc: &mut Engine, outcome: std::result::Result<(), E>) {
    if let Err(failure) = outcome {
        uc.data_mut().fail(failure.into());
    }
}

pub fn read_register(uc: &Engine, register: Register) -> u64 {
    return uc.reg_read(register).unwrap_or(0);
}

pub fn ip(uc: &Engine) -> u64 {
    read_register(uc, uc.data().arch.ip)
}

pub fn register_state(uc: &Engine, arch: &Arch) -> Object {
    return arch
        .gpr
        .iter()
        .chain([&("rflags", Register::Eflags)])
        .map(|(name, register)| (name.to_string(), read_register(uc, *register).into()))
        .collect();
}

pub fn merge(mut base: Object, extra: Object) -> Object {
    base.extend(extra);
    return base;
}

/// Where the memory ends that goes on without a gap from `address`.
pub fn mapped_end(uc: &Engine, address: u64) -> u64 {
    let mut regions = uc.mem_regions();
    regions.sort_unstable_by_key(|region| region.begin);
    return regions.iter().fold(address, |end, region| {
        if region.begin <= end && end <= region.end {
            return region.end.saturating_add(1);
        }
        return end;
    });
}

pub fn is_mapped(uc: &Engine, address: u64) -> bool {
    uc.mem_regions()
        .iter()
        .any(|region| region.begin <= address && address <= region.end)
}

pub fn map_step_area(uc: &mut Engine, permissions: Permission) -> Result<()> {
    let arch = uc.data().arch;
    if !uc.data().trace.step_area_mapped {
        uc.mem_map(arch.step_area, arch.step_size, permissions)?;
        uc.data_mut().trace.step_area_mapped = true;
    }
    return Ok(());
}

pub fn restore_context(uc: &mut Engine, saved: &Option<Context>) {
    if let Some(saved) = saved {
        uc.context_restore(saved);
    }
}

pub fn write_exception_record(uc: &mut Engine, address: u64, code: u64, ip: u64) -> Result<()> {
    let arch = uc.data().arch;
    let information = round_up(12 + 2 * arch.ptr, arch.ptr);
    let mut record = vec![0u8; (information + 15 * arch.ptr) as usize];
    write_u32(&mut record, 0, code)?;
    arch.write_ptr(&mut record, 8 + arch.ptr_len(), ip)?;
    uc.mem_write(address, &record)?;
    return Ok(());
}

pub fn add_event(uc: &mut Engine, kind: EventKind, address: u64, details: Object) {
    let tracer = uc.data_mut();
    let event = Event {
        kind,
        address,
        instruction_count: tracer.trace.blocks,
        details,
    };
    if let Some(diagnostics) = &tracer.trace.diagnostics {
        if let Err(failure) = diagnostics.record(&event) {
            tracer.fail(failure);
        }
    }
    if !tracer.trace.keep_events {
        tracer.trace.events.clear();
    }
    tracer.trace.events.push(event);
}

pub fn stop_event(uc: &mut Engine) {
    let tracer = uc.data_mut();
    let Some(index) = tracer.trace.events.len().checked_sub(1) else {
        return;
    };
    // A program that gives up says why before it ends.
    if let Some(text) = tracer.process.dialog_text.take() {
        let details = &mut tracer.trace.events[index].details;
        details.insert("dialog_text".to_string(), text.into());
    }
    if let Platform::Bit32(_) = uc.data().platform {
        bit32::trap_flag::close(uc);
    }
    uc.emu_stop();
    uc.data_mut().unpack.stop_reason = Some(index);
}

pub fn stop(uc: &mut Engine, kind: EventKind, address: u64, details: Object) {
    add_event(uc, kind, address, details);
    stop_event(uc);
}

pub fn heap_allocate(uc: &mut Engine, size: u64) -> Result<u64> {
    let size = size.max(1);
    return try_heap_allocate(uc, size, HEAP_ALIGNMENT)?.ok_or_else(|| {
        error(format!(
            "synthetic heap exhausted allocating 0x{:X} bytes",
            size
        ))
    });
}

/// Maps the heap behind an image that ends at `start`. When a loader mapped the
/// image into a larger block, the rest of that block comes in between. It counts
/// as part of the heap, so that the output can include both without a gap.
pub fn map_image_heap(uc: &mut Engine, start: u64) -> Result<()> {
    let tracer = uc.data();
    let block_end = tracer
        .allocation_at(start - 1)
        .map_or(start, |(base, size)| base + size);
    let limit = block_end + tracer.arch.emu_heap_size;
    let end = uc
        .mem_regions()
        .iter()
        .filter(|region| region.end >= block_end)
        .map(|region| region.begin.max(block_end))
        .fold(limit, u64::min);
    if end > block_end {
        uc.mem_map(block_end, end - block_end, Permission::ALL)?;
    }
    let process = &mut uc.data_mut().process;
    process.image_heap = (start, end);
    process.image_heap_cursor = block_end;
    Ok(())
}

pub fn load_emu_module(uc: &mut Engine, name: &str) -> Result<()> {
    let tracer = uc.data();
    let catalog = Rc::clone(&tracer.catalog);
    let Ok(records) = catalog.exports(name) else {
        return Ok(());
    };
    let mut symbols = BTreeSet::new();
    add_export_symbols(&mut symbols, records)?;
    let arch = tracer.arch;
    // Module names alias bases (api sets, local paths), so the name count is
    // not the number of slots in use.
    let used: HashSet<u64> = tracer.process.module_bases.values().copied().collect();
    let base = (0..)
        .map(|index| arch.emu_module_base + index * arch.emu_module_stride)
        .find(|base| !used.contains(base) && !is_mapped(uc, *base))
        .ok_or_else(|| error("no free emulated module slot"))?;
    let wow64 = match &tracer.platform {
        Platform::Bit32(state) => Some(state.wow64),
        Platform::Bit64(_) => None,
    };
    let argument_count =
        |symbol: &str| api::bit32::handler(symbol).map(|handler| handler.argument_count);
    let mut modules = EmuModules::default();
    match wow64 {
        Some(wow64) => {
            let format = Bit32Modules {
                wow64,
                argument_count: &argument_count,
            };
            map_emu_module(uc, &catalog, &format, name, &symbols, base, &mut modules)?;
        }
        None => map_emu_module(
            uc,
            &catalog,
            &Bit64Modules,
            name,
            &symbols,
            base,
            &mut modules,
        )?,
    }
    let tracer = uc.data_mut();
    for (target, key) in modules.target_labels {
        let handler = match &key.1 {
            Symbol::Name(name) => api::handler(&tracer.platform, &handler_key(name)),
            Symbol::Ordinal(_) => None,
        };
        tracer
            .imports
            .targets
            .insert(target, Rc::new(ImportTarget { key, handler }));
    }
    let process = &mut tracer.process;
    let unwind_ex = ExportKey::Name("RtlUnwindEx".to_string());
    process.known.rtl_unwind_ex.extend(
        modules
            .export_lookup
            .iter()
            .filter(|((_, key), _)| *key == unwind_ex)
            .map(|(_, address)| *address),
    );
    process.export_lookup.extend(modules.export_lookup);
    process.module_bases.extend(modules.module_bases);
    process.module_paths.insert(base, catalog.module_path(name));
    let mut loader_data = process.loader_data;
    let module = system_module(uc, &catalog, name, base)?;
    loader_data.add(uc, arch, &module)?;
    uc.data_mut().process.loader_data = loader_data;
    return Ok(());
}

pub fn try_heap_allocate(uc: &mut Engine, size: u64, alignment: u64) -> Result<Option<u64>> {
    let tracer = uc.data_mut();
    let arch = tracer.arch;
    let process = &mut tracer.process;
    let size = size.max(1);
    let span = round_up(size, HEAP_ALIGNMENT);
    let take = |cursor: &mut u64, heap_end: u64| {
        let address = round_up(*cursor, alignment);
        let end = address.saturating_add(span);
        if end > heap_end {
            return None;
        }
        *cursor = end;
        return Some(address);
    };
    let process_heap_end = arch.emu_heap_base + arch.emu_heap_size;
    let address = take(&mut process.image_heap_cursor, process.image_heap.1)
        .or_else(|| take(&mut process.process_heap_cursor, process_heap_end))
        .or_else(|| take_free_block(process, span, alignment));
    let Some(address) = address else {
        return Ok(None);
    };
    process.heap_allocations.insert(address, size);
    uc.mem_write(address, &vec![0; size as usize])?;
    return Ok(Some(address));
}

fn take_free_block(process: &mut Process, span: u64, alignment: u64) -> Option<u64> {
    if alignment != HEAP_ALIGNMENT {
        return None;
    }
    let (&size, blocks) = process.free_blocks.range_mut(span..).next()?;
    let address = blocks.pop_first()?;
    if blocks.is_empty() {
        process.free_blocks.remove(&size);
    }
    return Some(address);
}

pub fn heap_release(uc: &mut Engine, address: u64) {
    let process = &mut uc.data_mut().process;
    if let Some(size) = process.heap_allocations.get(&address) {
        let span = round_up((*size).max(1), HEAP_ALIGNMENT);
        process.free_blocks.entry(span).or_default().insert(address);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_computer_that_stands_still_does_not_use_up_the_time() {
        let step = TimeLimit::STEP;
        let mut limit = TimeLimit::new(3 * step);
        let mut look_after = |passed: Duration| {
            limit.last_look -= passed;
            return limit.next_step();
        };
        assert_eq!(look_after(Duration::ZERO), step);
        assert_eq!(look_after(Duration::from_secs(3600)), step);
        assert!(look_after(step) <= step);
        assert_eq!(look_after(step), Duration::ZERO);
        assert_eq!(look_after(Duration::ZERO), Duration::ZERO);
    }
    use crate::arch::{BIT32, BIT64};
    use crate::testing::{engine, place};

    #[test]
    fn the_heap_of_a_new_image_leaves_earlier_blocks_alone() {
        for arch in [&BIT64, &BIT32] {
            let mut uc = engine(arch);
            let earlier = place(&mut uc, b"kept by the loader");
            // The heap behind the new image has one page before the next region.
            let start = 0x3456_0000;
            uc.mem_map(start + PAGE_SIZE, PAGE_SIZE, Permission::ALL)
                .unwrap();
            map_image_heap(&mut uc, start).unwrap();
            assert_eq!(place(&mut uc, &[1; 0x20]), start);
            let large = place(&mut uc, &[2; 0x2000]);
            assert!(large >= earlier + 0x20, "{:x} {:x}", large, earlier);
            let content = uc.mem_read_as_vec(earlier, 18).unwrap();
            assert_eq!(content, b"kept by the loader");
            // What fits behind the image still goes there.
            assert_eq!(place(&mut uc, &[3; 0x10]), start + 0x20);
            assert_eq!(try_heap_allocate(&mut uc, 0x100_0000, 16).unwrap(), None);
        }
    }
}
