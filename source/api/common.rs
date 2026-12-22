use std::collections::HashSet;
use std::fs;
use std::rc::Rc;

use serde_json::{json, Value};
use x86rc_emu::Permission;

use crate::api::bit32::memory::{memory_arguments, with_memory};
use crate::api::text::CodePage;
use crate::api::{
    bit32, dialog, entry, file, finish_query, process, resource, settings, startup, stream,
    writable_range, write_region, ApiResult, Arguments, Call, Handler, Query, Reply, ReturnLength,
    Target,
};
use crate::binary;
use crate::error::{error, Result};
use crate::guest::{
    decode_utf16_strict, read_ascii, read_ptr, read_u32, read_u64_if_set, read_unicode_bytes,
    read_unicode_string, read_utf16, unicode_string_header, utf16_bytes, write_ptr_if_set,
    write_u32_if_set, write_uint,
};
use crate::pe::Pe;
use crate::report::{hex, to_object, Object};
use crate::tracer::{
    heap_release, load_emu_module, try_heap_allocate, Engine, Platform, Process, HEAP_ALIGNMENT,
};
use crate::windows::constants::{
    ERROR_BAD_LENGTH, ERROR_INSUFFICIENT_BUFFER, ERROR_INVALID_HANDLE, ERROR_INVALID_PARAMETER,
    ERROR_MOD_NOT_FOUND, ERROR_NOACCESS, ERROR_NOT_ENOUGH_MEMORY, ERROR_PROC_NOT_FOUND, MEM_COMMIT,
    MEM_FREE, MEM_IMAGE, MEM_MAPPED, MEM_PRIVATE, MEM_RELEASE, MEM_RESERVE, PAGE_EXECUTE_READ,
    PAGE_EXECUTE_WRITECOPY, PAGE_NOACCESS, PAGE_READWRITE, PARENT_ID, PROCESS_ID,
    STATUS_ACCESS_DENIED, STATUS_ACCESS_VIOLATION, STATUS_BUFFER_TOO_SMALL,
    STATUS_DATATYPE_MISALIGNMENT, STATUS_INFO_LENGTH_MISMATCH, STATUS_INVALID_ADDRESS,
    STATUS_INVALID_HANDLE, STATUS_INVALID_PARAMETER, STATUS_NOT_IMPLEMENTED,
    STATUS_OBJECT_NAME_NOT_FOUND, STATUS_OBJECT_TYPE_MISMATCH, STATUS_PORT_NOT_SET, THREAD_ID,
};
use crate::windows::files::Handle;
use crate::windows::memory::{freed_pages, MemoryError, VirtualMemory};
use crate::windows::{
    basename, module_size, normalize_module_name, round_down, round_up, system32_path, ExportKey,
    NTDLL, PAGE_SIZE, REGION_ALIGNMENT,
};

pub const FIRM_PROVIDER: u64 = 0x4649_524D;
const RSMB_PROVIDER: u64 = 0x5253_4D42;

fn smbios_table() -> Vec<u8> {
    let mut system = vec![1, 27, 0x00, 0x01, 1, 2, 3, 4];
    system.extend_from_slice(&[
        0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee,
        0xff,
    ]);
    system.extend_from_slice(&[6, 5, 6]);
    system.extend_from_slice(b"Generic\0Desktop\0");
    system.extend_from_slice(b"1.0\0");
    system.extend_from_slice(b"00000000\0Standard\0Desktop\0\0");
    system.extend_from_slice(&[127, 4, 0xFF, 0xFF, 0, 0]);
    let mut table = vec![0, 3, 2, 0];
    table.extend_from_slice(&(system.len() as u32).to_le_bytes());
    table.extend_from_slice(&system);
    return table;
}

pub fn firmware_table(provider: u64, action: u64, table: u64) -> Option<Vec<u8>> {
    return match (provider, action, table) {
        (RSMB_PROVIDER, 0, _) => Some(vec![0; 4]),
        (RSMB_PROVIDER, 1, 0) => Some(smbios_table()),
        _ => None,
    };
}

pub fn put(data: &mut [u8], offset: u64, value: u64, size: usize) {
    let offset = offset as usize;
    data[offset..offset + size].copy_from_slice(&value.to_le_bytes()[..size]);
}

pub fn put_ptr(call: &Call, data: &mut [u8], offset: u64, value: u64) {
    put(data, offset, value, call.arch.ptr_len());
}

fn is_wow64(uc: &Engine) -> bool {
    return matches!(&uc.data().platform, Platform::Bit32(state) if state.wow64);
}

pub fn set_error(uc: &mut Engine, code: u64, result: u64) -> Result<Reply> {
    uc.data_mut().process.last_error = code;
    return Reply::status(result);
}

pub fn return_success(_uc: &mut Engine, _call: &Call, _: Arguments) -> Result<Reply> {
    return Reply::status(1);
}

pub fn return_zero(_uc: &mut Engine, _call: &Call, _: Arguments) -> Result<Reply> {
    return Reply::status(0);
}

pub fn get_version(uc: &mut Engine, _call: &Call, _: Arguments) -> Result<Reply> {
    let version = uc.data().catalog.windows;
    return Reply::status(
        u64::from(version.build) << 16 | u64::from(version.minor) << 8 | u64::from(version.major),
    );
}

fn version_info(uc: &mut Engine, address: u64, ansi: bool, rtl: bool) -> Result<Reply> {
    let version = uc.data().catalog.windows;
    let size = read_u32(uc, address)?;
    let (basic, extended) = if ansi { (148, 156) } else { (276, 284) };
    // The native call fills in the basic fields whatever the size is.
    if !rtl && size != basic && size != extended {
        return set_error(uc, ERROR_INSUFFICIENT_BUFFER, 0);
    }
    let no_service_pack = (20, if ansi { 1 } else { 2 }, 0);
    let mut fields = vec![
        (4, 4, version.major.into()),
        (8, 4, version.minor.into()),
        (12, 4, version.build.into()),
        (16, 4, version.platform_id.into()),
        no_service_pack,
    ];
    if size == extended {
        fields.extend([
            (basic, 2, version.service_pack_major.into()),
            (basic + 2, 2, version.service_pack_minor.into()),
            (basic + 4, 2, version.suite_mask.into()),
            (basic + 6, 1, version.product_type.into()),
        ]);
    }
    for (offset, width, value) in fields {
        write_uint(uc, address + offset, value, width)?;
    }
    return Reply::status(if rtl { 0 } else { 1 });
}

fn requested_module(uc: &Engine, name: u64, wide: bool) -> Result<String> {
    let text = if wide {
        read_utf16(uc, name)?
    } else {
        read_ascii(uc, name)?
    };
    return Ok(normalize_module_name(&text));
}

fn loaded_module(uc: &Engine, requested: &str) -> Option<u64> {
    let process = &uc.data().process;
    if let Some(base) = process.module_bases.get(requested) {
        return Some(*base);
    }
    // The input and what it mapped only have a path.
    let named: HashSet<u64> = process.module_bases.values().copied().collect();
    return process
        .module_paths
        .iter()
        .filter(|(base, path)| {
            let unnamed = **base != 0 && !named.contains(base);
            return unnamed && normalize_module_name(path) == requested;
        })
        .map(|(base, _)| *base)
        .min();
}

/// Whether the module behind `name`, which can be an API set, is loaded under
/// its own name or that of an API set.
fn is_host_loaded(uc: &Engine, name: &str) -> bool {
    let tracer = uc.data();
    let host = tracer.catalog.api_set_host(name).unwrap_or(name);
    return tracer
        .process
        .module_bases
        .keys()
        .any(|known| known == host || tracer.catalog.api_set_host(known) == Some(host));
}

/// `GetModuleHandle` and, with `load`, `LoadLibrary`. Catalog modules are
/// mapped on first load; dlls next to the input are mapped on either call, as
/// the loader would have mapped them for the input already. So are API sets of
/// a loaded module, and the module behind a loaded API set. Each gets a copy of
/// the exports instead of one handle for all, so that recovered imports keep
/// the name the program uses.
pub fn module_handle(uc: &mut Engine, name: u64, wide: bool, load: bool) -> Result<Reply> {
    if name == 0 {
        if load {
            return set_error(uc, ERROR_INVALID_PARAMETER, 0);
        }
        let arch = uc.data().arch;
        let image_base = read_ptr(uc, arch, arch.peb_base + 2 * arch.ptr)?;
        return Reply::value(image_base, to_object(json!({ "requested_module": null })));
    }
    let requested = requested_module(uc, name, wide)?;
    let mut details = to_object(json!({ "requested_module": requested }));
    if loaded_module(uc, &requested).is_none()
        && (load || uc.data().catalog.is_own_module(&requested) || is_host_loaded(uc, &requested))
    {
        load_emu_module(uc, &requested)?;
        let loaded = loaded_module(uc, &requested).is_some();
        details.insert("loaded".to_string(), loaded.into());
    }
    let Some(base) = loaded_module(uc, &requested) else {
        uc.data_mut().process.last_error = ERROR_MOD_NOT_FOUND;
        return Reply::value(0, details);
    };
    return Reply::value(base, details);
}

fn system_module_at(uc: &Engine, address: u64) -> Option<u64> {
    let holds = |base: u64| {
        let size = module_size(uc, base).unwrap_or(0);
        return base <= address && address < base + size;
    };
    let bases = uc.data().process.module_bases.values();
    return bases.copied().find(|base| holds(*base));
}

/// Base of the loaded module holding `address`. An image the input mapped
/// itself is not one, since the loader does not know it.
pub fn module_at(uc: &Engine, address: u64) -> Option<u64> {
    let tracer = uc.data();
    let process = &tracer.process;
    if tracer.in_module(address) {
        let known = process.module_paths.contains_key(&process.image_start);
        return known.then_some(process.image_start);
    }
    return system_module_at(uc, address);
}

fn get_module_filename(uc: &mut Engine, args: Arguments, wide: bool) -> Result<Reply> {
    let [module, buffer, ..] = *args;
    let capacity = args.dword(2);
    if capacity == 0 {
        return set_error(uc, ERROR_INSUFFICIENT_BUFFER, 0);
    }
    let Some(path) = uc.data().process.module_paths.get(&module).cloned() else {
        return set_error(uc, ERROR_MOD_NOT_FOUND, 0);
    };
    let (mut encoded, width) = if wide {
        (utf16_bytes(&path), 2)
    } else {
        let units: Vec<u16> = path.encode_utf16().collect();
        (CodePage::Ansi.encode(&units, b'?').0, 1)
    };
    let length = (encoded.len() / width) as u64;
    encoded.truncate(width * (capacity - 1) as usize);
    encoded.resize(encoded.len() + width, 0);
    uc.mem_write(buffer, &encoded)?;
    uc.data_mut().process.last_error = if length >= capacity {
        ERROR_INSUFFICIENT_BUFFER
    } else {
        0
    };
    return Reply::value(
        length.min(capacity),
        to_object(json!({ "module_path": path })),
    );
}

pub fn get_proc_address(uc: &mut Engine, _call: &Call, args: Arguments) -> Result<Reply> {
    let [module, name, ..] = *args;
    let (key, requested) = if name <= 0xFFFF {
        (ExportKey::Ordinal(name), Value::from(name))
    } else {
        let name = read_ascii(uc, name)?;
        (ExportKey::Name(name.clone()), Value::from(name))
    };
    let process = &mut uc.data_mut().process;
    let result = process.export_lookup.get(&(module, key)).copied();
    if result.is_none() {
        process.last_error = ERROR_PROC_NOT_FOUND;
    }
    return Reply::value(
        result.unwrap_or(0),
        to_object(json!({ "requested_export": requested })),
    );
}

pub fn local_alloc(uc: &mut Engine, _call: &Call, args: Arguments) -> Result<Reply> {
    let (flags, size) = (args.dword(0), args[1]);
    let details = to_object(json!({ "allocation_size": size, "allocation_flags": flags }));
    if flags & !0xF70 != 0 {
        return Reply::unsupported(details);
    }
    let result = match try_heap_allocate(uc, size, HEAP_ALIGNMENT)? {
        Some(address) => {
            uc.data_mut().process.local_allocations.insert(address);
            address
        }
        None => {
            uc.data_mut().process.last_error = ERROR_NOT_ENOUGH_MEMORY;
            0
        }
    };
    return Reply::value(result, details);
}

pub fn local_free(uc: &mut Engine, _call: &Call, args: Arguments) -> Result<Reply> {
    let memory = args[0];
    let process = &mut uc.data_mut().process;
    if memory == 0 {
        return Reply::status(0);
    }
    if process.local_allocations.remove(&memory) {
        process.heap_allocations.remove(&memory);
        return Reply::status(0);
    }
    return set_error(uc, ERROR_INVALID_HANDLE, memory);
}

/// A block too large for the synthetic heap gets a region of its own, as it
/// would from the real one.
fn allocate_region(uc: &mut Engine, call: &Call, size: u64) -> Option<u64> {
    let allocated = with_memory(uc, |memory, uc| {
        let flags = MEM_COMMIT | MEM_RESERVE;
        return memory.allocate(uc, call.arch, 0, size, 0, flags, PAGE_READWRITE);
    });
    let (address, _) = allocated.ok()?;
    uc.data_mut().process.heap_allocations.insert(address, size);
    return Some(address);
}

fn allocate(uc: &mut Engine, call: &Call, size: u64) -> Result<Reply> {
    let details = to_object(json!({ "allocation_size": size }));
    let address = match try_heap_allocate(uc, size, HEAP_ALIGNMENT)? {
        Some(address) => Some(address),
        None => allocate_region(uc, call, size),
    };
    return Reply::value(address.unwrap_or(0), details);
}

pub fn heap_reallocate(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    const ZERO_MEMORY: u64 = 8;
    const IN_PLACE_ONLY: u64 = 0x10;
    let [_, _, memory, size] = *args;
    let allocations = &mut uc.data_mut().process.heap_allocations;
    let Some(old_size) = allocations.get(&memory).copied() else {
        return Reply::status(0);
    };
    if size <= round_up(old_size.max(1), HEAP_ALIGNMENT) {
        allocations.insert(memory, size);
        if args.dword(1) & ZERO_MEMORY != 0 && size > old_size {
            uc.mem_write(memory + old_size, &vec![0; (size - old_size) as usize])?;
        }
        return Reply::status(memory);
    }
    if args.dword(1) & IN_PLACE_ONLY != 0 {
        return Reply::status(0);
    }
    let content = uc.mem_read_as_vec(memory, old_size as usize)?;
    let reply = allocate(uc, call, size)?;
    if let Some(address) = reply.result.value().filter(|address| *address != 0) {
        uc.mem_write(address, &content)?;
        heap_free(uc, call, args)?;
    }
    return Ok(reply);
}

pub fn heap_free(uc: &mut Engine, _call: &Call, args: Arguments) -> Result<Reply> {
    let block = args[2];
    let own_region = uc.data().process.heap_allocations.contains_key(&block)
        && uc.data().allocation_at(block).is_some_and(|(base, _)| base == block);
    if own_region {
        uc.data_mut().process.heap_allocations.remove(&block);
        let _ = with_memory(uc, |memory, uc| memory.free(uc, block, 0, MEM_RELEASE));
    } else {
        heap_release(uc, block);
    }
    return Reply::status(1);
}

pub fn heap_size(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    return Reply::status(
        uc.data()
            .process
            .heap_allocations
            .get(&args[2])
            .copied()
            .unwrap_or(call.arch.mask),
    );
}

fn is_managed(uc: &Engine, address: u64) -> bool {
    return uc.data().allocation_at(address).is_some();
}

/// Base and size of the block from the synthetic heap that holds `address`.
pub fn heap_block(uc: &Engine, address: u64) -> Option<(u64, u64)> {
    if is_managed(uc, address) {
        return None;
    }
    let blocks = uc.data().process.heap_allocations.iter();
    return blocks
        .map(|(&base, &size)| (base, size))
        .find(|&(base, size)| base <= address && address < base.saturating_add(size));
}

/// Protection changes to the traced image are reported but not applied: the
/// tracer owns its page permissions (packed sections stay non-executable until
/// their restored code runs), whether the image was mapped at startup or by
/// the binary itself. The same goes for what the memory manager does not know.
pub fn protection_applies(uc: &Engine, address: u64) -> bool {
    return is_managed(uc, address) && !uc.data().in_module(address);
}

/// Serves a request for pages from the synthetic heap, as a new block or as
/// part of a reservation that came from there and is committed already. That
/// heap follows the image, so what an image keeps there can be written to the
/// output with it. The blocks of a loader get regions instead, because one of
/// them becomes the image, and so do requests that do not fit or are placed.
fn heap_pages(
    uc: &mut Engine,
    [address, size]: [u64; 2],
    flags: u32,
) -> Result<Option<(u64, u64)>> {
    if address == 0 && size != 0 && !uc.data().discovery.loader {
        let size = round_up(size, PAGE_SIZE);
        let base = try_heap_allocate(uc, size, REGION_ALIGNMENT)?;
        return Ok(base.map(|base| (base, size)));
    }
    let committed = flags & MEM_RESERVE == 0 && heap_block(uc, address).is_some();
    let start = round_down(address, PAGE_SIZE);
    let end = round_up(address.saturating_add(size), PAGE_SIZE);
    return Ok(committed.then_some((start, end - start)));
}

fn virtual_alloc(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let [address, size, ..] = *args;
    if let Some((base, _)) = heap_pages(uc, [address, size], args.dword(2) as u32)? {
        let mut details = bit32::memory::request_details(args);
        details.insert("base_address".to_string(), base.into());
        return Reply::value(base, details);
    }
    return bit32::memory::virtual_alloc(uc, call, args);
}

/// `NtAllocateVirtualMemory` of a 64-bit process, which gets its memory from
/// the same places as `VirtualAlloc`. The heap is too high up for requests that
/// limit the address.
fn nt_allocate_virtual_memory(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let [process, base, zero_bits, size] = *args;
    let flags = call.stack_dword(uc, 4)? as u32;
    let requested = memory_arguments(uc, call, process, base, size);
    if let Some((address, length)) = requested.ok().filter(|_| zero_bits == 0) {
        if let Some(region) = heap_pages(uc, [address, length], flags)? {
            write_region(uc, call, (base, size), region)?;
            let details = json!({ "base_address": region.0, "region_size": region.1 });
            return Reply::value(0, to_object(details));
        }
    }
    return bit32::memory::nt_allocate_virtual_memory(uc, call, args);
}

/// Frees pages that came from the synthetic heap. It gets no memory back, but a
/// block that was released is no longer written to the output.
fn free_heap_pages(
    uc: &mut Engine,
    [address, size]: [u64; 2],
    flags: u32,
) -> Option<std::result::Result<(u64, u64), MemoryError>> {
    let (base, block_size) = heap_block(uc, address)?;
    let block = (base, round_up(block_size, PAGE_SIZE));
    let freed = freed_pages(block, (address, size), flags);
    if flags == MEM_RELEASE && freed.as_ref().is_ok_and(|pages| *pages == block) {
        uc.data_mut().process.heap_allocations.remove(&base);
    }
    return Some(freed);
}

fn nt_free_virtual_memory(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let [process, base, size, flags] = *args;
    if let Ok((address, length)) = memory_arguments(uc, call, process, base, size) {
        match free_heap_pages(uc, [address, length], flags as u32) {
            Some(Ok(pages)) => {
                write_region(uc, call, (base, size), pages)?;
                return Reply::status(0);
            }
            Some(Err(failure)) => return Reply::status(failure.status()),
            None => {}
        }
    }
    return bit32::memory::nt_free_virtual_memory(uc, call, args);
}

fn virtual_free(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let [address, size, ..] = *args;
    let flags = args.dword(2) as u32;
    if flags & MEM_RELEASE == 0 || size == 0 {
        match free_heap_pages(uc, [address, size], flags) {
            Some(Ok(_)) => return Reply::status(1),
            Some(Err(failure)) => return bit32::memory::memory_error(uc, failure),
            None => {}
        }
    }
    return bit32::memory::virtual_free(uc, call, args);
}

fn set_process_affinity(process: &mut Process, mask: u64) -> bool {
    if mask == 0 || mask & !process.system_affinity_mask != 0 {
        return false;
    }
    process.process_affinity_mask = mask;
    process.thread_affinity_mask &= mask;
    if process.thread_affinity_mask == 0 {
        process.thread_affinity_mask = mask;
    }
    return true;
}

fn set_thread_affinity(process: &mut Process, mask: u64) -> bool {
    if mask == 0 || mask & !process.process_affinity_mask != 0 {
        return false;
    }
    process.thread_affinity_mask = mask;
    return true;
}

fn set_affinity_information(
    uc: &mut Engine,
    call: &Call,
    mut details: Object,
    [input, length]: [u64; 2],
    handle_error: Option<u64>,
    apply: fn(&mut Process, u64) -> bool,
) -> Result<Reply> {
    if length != call.arch.ptr {
        return Reply::value(STATUS_INFO_LENGTH_MISMATCH, details);
    }
    if let Some(status) = handle_error {
        return Reply::value(status, details);
    }
    let Ok(mask) = read_ptr(uc, call.arch, input) else {
        return Reply::value(STATUS_ACCESS_VIOLATION, details);
    };
    details.insert("affinity_mask".to_string(), hex(mask));
    let accepted = apply(&mut uc.data_mut().process, mask);
    let status = if accepted {
        0
    } else {
        STATUS_INVALID_PARAMETER
    };
    return Reply::value(status, details);
}

fn refuse(call: &Call, status: u64, details: Object) -> Result<Reply> {
    if call.arch.bits == 32 {
        return Reply::value(status, details);
    }
    return Reply::unsupported(details);
}

pub fn nt_set_information_process(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let [handle, _, input, _] = *args;
    let (class, length) = (args.dword(1), args.dword(3));
    let details = to_object(
        json!({ "handle": handle, "information_class": class, "input_address": input, "input_length": length }),
    );
    let handle_error = (handle != call.current_process()).then_some(STATUS_INVALID_HANDLE);
    if class == 21 {
        return set_affinity_information(
            uc,
            call,
            details,
            [input, length],
            handle_error,
            set_process_affinity,
        );
    }
    if class != 40 {
        return Reply::unsupported(details);
    }
    let size = 8 + call.arch.ptr;
    let failure = handle_error.or((length != size).then_some(STATUS_INFO_LENGTH_MISMATCH));
    if let Some(status) = failure {
        return refuse(call, status, details);
    }
    let Ok(value) = uc.mem_read_as_vec(input, size as usize) else {
        return refuse(call, STATUS_ACCESS_VIOLATION, details);
    };
    if value.iter().any(|byte| *byte != 0) {
        return Reply::unsupported(details);
    }
    return Reply::value(0, details);
}

fn process_information_blob(uc: &Engine, call: &Call, class: u64) -> Option<Vec<u8>> {
    let process = &uc.data().process;
    let ptr = call.arch.ptr;
    return match class {
        0 => {
            let mut info = vec![0u8; 6 * ptr as usize];
            put(&mut info, 0, 0x103, 4);
            put_ptr(call, &mut info, ptr, call.arch.peb_base);
            put_ptr(call, &mut info, 2 * ptr, process.process_affinity_mask);
            put(&mut info, 3 * ptr, 8, 4);
            put_ptr(call, &mut info, 4 * ptr, PROCESS_ID);
            put_ptr(call, &mut info, 5 * ptr, PARENT_ID);
            Some(info)
        }
        12 => Some(vec![0; 4]),
        21 => Some(process.process_affinity_mask.to_le_bytes()[..ptr as usize].to_vec()),
        7 | 30 => Some(vec![0; ptr as usize]),
        // ProcessWow64Information: the 32-bit PEB under WoW64, zero otherwise.
        26 => {
            let mut info = vec![0u8; ptr as usize];
            if is_wow64(uc) {
                put_ptr(call, &mut info, 0, uc.data().arch.peb_base);
            }
            Some(info)
        }
        31 => Some(vec![1, 0, 0, 0]),
        _ => None,
    };
}

fn query_wow64_debug_information(
    uc: &mut Engine,
    call: &Call,
    args: Arguments,
    mut details: Object,
) -> Result<Reply> {
    let [handle, _, output, _] = *args;
    let (class, length) = (args.dword(1), args.dword(3));
    let Ok(returned) = call.stack_slot(uc, 4) else {
        return Reply::value(STATUS_ACCESS_VIOLATION, details);
    };
    details.insert("return_length_address".to_string(), hex(returned));
    if returned != 0 && !writable_range(uc, returned, 4) {
        return Reply::value(STATUS_ACCESS_VIOLATION, details);
    }
    let result = if length != 4 {
        STATUS_INFO_LENGTH_MISMATCH
    } else if let Some(status) = call.handle_error(uc, handle, Target::Process) {
        status
    } else if !writable_range(uc, output, 4) {
        STATUS_ACCESS_VIOLATION
    } else if class == 30 {
        STATUS_PORT_NOT_SET
    } else {
        uc.mem_write(output, &[0; 4])?;
        0
    };
    let return_length = if result == 0 || result == STATUS_PORT_NOT_SET {
        4
    } else {
        0xFFFF_FFFC
    };
    write_u32_if_set(uc, returned, return_length)?;
    details.insert("return_length".to_string(), return_length.into());
    return Reply::value(result, details);
}

pub fn nt_query_information_process(
    uc: &mut Engine,
    call: &Call,
    args: Arguments,
) -> Result<Reply> {
    let [handle, _, output, _] = *args;
    let (class, length) = (args.dword(1), args.dword(3));
    let mut details = to_object(
        json!({ "handle": handle, "information_class": class, "output_address": hex(output), "output_length": length }),
    );
    if call.arch.ptr == 4 && is_wow64(uc) && matches!(class, 7 | 30) {
        return query_wow64_debug_information(uc, call, args, details);
    }
    let Some(info) = process_information_blob(uc, call, class) else {
        return Reply::unsupported(details);
    };
    if length != 0 && output & 3 != 0 {
        return Reply::value(STATUS_DATATYPE_MISALIGNMENT, details);
    }
    let Ok(returned) = call.stack_slot(uc, 4) else {
        return Reply::value(STATUS_ACCESS_VIOLATION, details);
    };
    details.insert("return_length_address".to_string(), hex(returned));
    let handle_error = if class == 12 {
        (handle != call.current_process()).then_some(STATUS_INVALID_HANDLE)
    } else {
        call.handle_error(uc, handle, Target::Process)
    };
    let query = Query {
        output,
        length,
        returned,
        exact: true,
        store: ReturnLength::Checked,
    };
    let result = finish_query(uc, &query, &info, handle_error)?;
    return Reply::value(
        if result == 0 && class == 30 {
            STATUS_PORT_NOT_SET
        } else {
            result
        },
        details,
    );
}

fn basic_information_bytes(
    call: &Call,
    [base, allocation, size]: [u64; 3],
    [allocation_protect, state, protect, kind]: [u32; 4],
) -> Vec<u8> {
    let ptr = call.arch.ptr;
    let mut info = vec![0u8; call.arch.nt.memory_basic_information_size as usize];
    put_ptr(call, &mut info, 0, base);
    put_ptr(call, &mut info, ptr, allocation);
    put(&mut info, 2 * ptr, allocation_protect.into(), 4);
    put_ptr(call, &mut info, 3 * ptr, size);
    put(&mut info, 4 * ptr, state.into(), 4);
    put(&mut info, 4 * ptr + 4, protect.into(), 4);
    put(&mut info, 4 * ptr + 8, kind.into(), 4);
    return info;
}

fn region_basic_information(uc: &Engine, call: &Call, page: u64) -> Result<Vec<u8>> {
    let tracer = uc.data();
    let regions = uc.mem_regions();
    let Some(region) = regions
        .iter()
        .find(|region| region.begin <= page && page <= region.end)
    else {
        let end = regions
            .iter()
            .map(|region| region.begin)
            .filter(|begin| *begin > page)
            .min()
            .unwrap_or(call.arch.user_top);
        return Ok(basic_information_bytes(
            call,
            [page, 0, end - page],
            [0, MEM_FREE, PAGE_NOACCESS, 0],
        ));
    };
    let mut allocation = region.begin;
    let mut protection = VirtualMemory::protection_of(region.permission.bits());
    let mut original = None;
    let mut kind = MEM_PRIVATE;
    let mut end = region.end + 1;
    // Blocks at the start of a region are those of `heap_pages`.
    let block = heap_block(uc, page).filter(|(base, _)| base % REGION_ALIGNMENT == 0);
    if let Some((base, size)) = block {
        allocation = base;
        protection = 4;
        end = base + round_up(size, PAGE_SIZE);
    } else if call.arch.emu_heap_base <= page
        && page < call.arch.emu_heap_base + call.arch.emu_heap_size
    {
        allocation = call.arch.emu_heap_base;
        protection = 4;
    } else if tracer.process.image_heap.0 <= page && page < tracer.process.image_heap.1 {
        allocation = tracer.process.image_heap.0;
        protection = 4;
    } else if tracer.in_module(page) {
        allocation = tracer.process.image_start;
        kind = MEM_IMAGE;
    } else if tracer
        .process
        .module_bases
        .values()
        .any(|base| *base == region.begin)
        || region.begin == call.arch.host_image_base
    {
        // The tracer changes the permissions to notice calls into a library.
        protection = PAGE_EXECUTE_READ;
        original = Some(PAGE_EXECUTE_WRITECOPY);
        kind = MEM_IMAGE;
    } else if let Some(view) = tracer.process.files.view_at(region.begin) {
        kind = if view.image { MEM_IMAGE } else { MEM_MAPPED };
    }
    return Ok(basic_information_bytes(
        call,
        [page, allocation, end - page],
        [original.unwrap_or(protection), MEM_COMMIT, protection, kind],
    ));
}

fn basic_information(uc: &Engine, call: &Call, address: u64) -> Result<Option<Vec<u8>>> {
    if address >= uc.data().arch.user_top {
        return Ok(None);
    }
    if let Some(info) = uc.data().memory().query(address) {
        return Ok(Some(basic_information_bytes(
            call,
            [info.base_address, info.allocation_base, info.region_size],
            [info.allocation_protect, info.state, info.protect, info.kind],
        )));
    }
    return region_basic_information(uc, call, round_down(address, PAGE_SIZE)).map(Some);
}

fn mapped_path(uc: &Engine, address: u64) -> Option<String> {
    let tracer = uc.data();
    let process = &tracer.process;
    if let Some(view) = process.files.view_containing(address) {
        return Some(
            process
                .module_paths
                .get(&view.base)
                .cloned()
                .unwrap_or_else(|| system32_path(&view.name)),
        );
    }
    if tracer.in_module(address) {
        return process.module_paths.get(&process.image_start).cloned();
    }
    let base = system_module_at(uc, address)?;
    return process.module_paths.get(&base).cloned();
}

fn query_mapped_filename(
    uc: &mut Engine,
    call: &Call,
    [address, output, length, returned]: [u64; 4],
) -> Result<u64> {
    if uc.data().memory().is_view(address) {
        return Ok(STATUS_INVALID_ADDRESS);
    }
    let Some(mut path) = mapped_path(uc, address) else {
        return Ok(STATUS_INVALID_ADDRESS);
    };
    if !path.starts_with('\\') {
        path = format!("\\??\\{}", path);
    }
    let encoded = utf16_bytes(&path);
    let header_size = 2 * call.arch.ptr;
    let required = header_size + encoded.len() as u64 + 2;
    if returned != 0 && !writable_range(uc, returned, call.arch.ptr) {
        return Ok(STATUS_ACCESS_VIOLATION);
    }
    write_ptr_if_set(uc, call.arch, returned, required)?;
    if length < required {
        return Ok(STATUS_BUFFER_TOO_SMALL);
    }
    if !writable_range(uc, output, required) {
        return Ok(STATUS_ACCESS_VIOLATION);
    }
    let mut data = unicode_string_header(call.arch, encoded.len() as u64, output + header_size);
    data.extend_from_slice(&encoded);
    data.extend_from_slice(&[0, 0]);
    uc.mem_write(output, &data)?;
    return Ok(0);
}

fn query_basic_information(
    uc: &mut Engine,
    call: &Call,
    [address, output, length, returned]: [u64; 4],
) -> Result<u64> {
    if length < call.arch.nt.memory_basic_information_size {
        return Ok(STATUS_INFO_LENGTH_MISMATCH);
    }
    let Some(info) = basic_information(uc, call, address)? else {
        return Ok(STATUS_INVALID_PARAMETER);
    };
    if !writable_range(uc, output, info.len() as u64) {
        return Ok(STATUS_ACCESS_VIOLATION);
    }
    uc.mem_write(output, &info)?;
    write_ptr_if_set(uc, call.arch, returned, info.len() as u64)?;
    return Ok(0);
}

pub fn nt_query_virtual_memory(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let [process, address, _, output] = *args;
    let class = args.dword(2);
    let details = to_object(json!({ "memory_address": address, "information_class": class }));
    if class != 0 && !(class == 2 && call.arch.bits == 32) {
        return Reply::unsupported(details);
    }
    let length = call.stack_slot(uc, 4)?;
    let returned = call.stack_slot(uc, 5)?;
    if process != call.current_process() {
        return Reply::value(STATUS_INVALID_HANDLE, details);
    }
    let query = [address, output, length, returned];
    let result = if class == 0 {
        query_basic_information(uc, call, query)?
    } else {
        query_mapped_filename(uc, call, query)?
    };
    return Reply::value(result, details);
}

pub fn virtual_query(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let [address, output, length, _] = *args;
    return match query_basic_information(uc, call, [address, output, length, 0])? {
        0 => Reply::status(call.arch.nt.memory_basic_information_size),
        STATUS_INFO_LENGTH_MISMATCH => set_error(uc, ERROR_BAD_LENGTH, 0),
        STATUS_ACCESS_VIOLATION => set_error(uc, ERROR_NOACCESS, 0),
        _ => set_error(uc, ERROR_INVALID_PARAMETER, 0),
    };
}

pub fn nt_set_information_thread(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let [handle, _, data, _] = *args;
    let (class, length) = (args.dword(1), args.dword(3));
    let details = to_object(
        json!({ "handle": handle, "information_class": class, "input_address": data, "input_length": length }),
    );
    let handle_error = call.handle_error(uc, handle, Target::Thread);
    if let Some(status) = handle_error.filter(|_| call.arch.bits == 32) {
        return Reply::value(status, details);
    }
    if class == 4 {
        return set_affinity_information(
            uc,
            call,
            details,
            [data, length],
            handle_error,
            set_thread_affinity,
        );
    }
    if class != 17 {
        return Reply::unsupported(details);
    }
    let failure = (length != 0)
        .then_some(STATUS_INFO_LENGTH_MISMATCH)
        .or(handle_error);
    if let Some(status) = failure {
        return Reply::value(status, details);
    }
    uc.data_mut().process.thread_hidden_from_debugger = true;
    return Reply::value(0, details);
}

pub fn nt_close(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    // Windows has pseudo handles down to -6, which closing does nothing to.
    const PSEUDO_HANDLES: u64 = 6;
    let lasting =
        args[0] > call.arch.mask - PSEUDO_HANDLES || startup::is_standard_handle(uc, args[0]);
    let handles = &mut uc.data_mut().process.files.handles;
    let known = lasting || handles.remove(&args[0]).is_some();
    return Reply::value(
        if known { 0 } else { STATUS_INVALID_HANDLE },
        to_object(json!({ "handle": args[0], "known_handle": known })),
    );
}

pub fn close_handle(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let reply = nt_close(uc, call, args)?;
    let ApiResult::Return(result) = reply.result else {
        return Ok(reply);
    };
    if result != 0 {
        uc.data_mut().process.last_error = ERROR_INVALID_HANDLE;
    }
    return Reply::value(u64::from(result == 0), reply.details);
}

pub fn nt_create_debug_object(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let [output, _, attributes, _] = *args;
    let flags = args.dword(3);
    let mut details = to_object(
        json!({ "output_address": output, "desired_access": args.dword(1), "object_attributes": attributes, "flags": flags }),
    );
    if !writable_range(uc, output, call.arch.ptr) {
        return Reply::value(STATUS_ACCESS_VIOLATION, details);
    }
    if flags & !1 != 0 {
        return Reply::value(STATUS_INVALID_PARAMETER, details);
    }
    if attributes != 0 {
        let size = 6 * call.arch.ptr;
        if attributes & (call.arch.ptr - 1) != 0 {
            return Reply::value(STATUS_DATATYPE_MISALIGNMENT, details);
        }
        let Ok(block) = uc.mem_read_as_vec(attributes, size as usize) else {
            return Reply::value(STATUS_ACCESS_VIOLATION, details);
        };
        if u64::from(binary::read_u32(&block, 0)?) != size {
            return Reply::value(STATUS_INVALID_PARAMETER, details);
        }
        if block[call.arch.ptr_len()..].iter().any(|byte| *byte != 0) {
            return Reply::unsupported(details);
        }
    }
    let handle = uc
        .data_mut()
        .process
        .files
        .add_handle(Handle::DebugObject);
    write_ptr_if_set(uc, call.arch, output, handle)?;
    details.insert("handle".to_string(), handle.into());
    return Reply::value(0, details);
}

pub fn nt_query_object(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let [handle, _, output, _] = *args;
    let (class, length) = (args.dword(1), args.dword(3));
    let mut details = to_object(
        json!({ "handle": handle, "information_class": class, "output_address": output, "output_length": length }),
    );
    if class != 2 {
        return Reply::unsupported(details);
    }
    if length != 0 && output & (call.arch.ptr - 1) != 0 {
        return Reply::value(STATUS_DATATYPE_MISALIGNMENT, details);
    }
    let Ok(returned) = call.stack_slot(uc, 4) else {
        return Reply::value(STATUS_ACCESS_VIOLATION, details);
    };
    details.insert("return_length_address".to_string(), returned.into());
    if (length != 0 && !writable_range(uc, output, length))
        || (returned != 0 && !writable_range(uc, returned, 4))
    {
        return Reply::value(STATUS_ACCESS_VIOLATION, details);
    }
    let handles = &uc.data().process.files.handles;
    match handles.get(&handle) {
        None => return Reply::value(STATUS_INVALID_HANDLE, details),
        Some(Handle::DebugObject) => {}
        Some(_) => return Reply::unsupported(details),
    }
    let count = handles
        .values()
        .filter(|handle| matches!(handle, Handle::DebugObject))
        .count() as u64;
    let name = utf16_bytes("DebugObject\0");
    let header_size = call.arch.nt.object_type_information_size;
    let mut info = vec![0u8; (header_size + name.len() as u64) as usize];
    let name_length = name.len() as u64 - 2;
    let header = unicode_string_header(call.arch, name_length, output + header_size);
    info[..header.len()].copy_from_slice(&header);
    put(&mut info, 2 * call.arch.ptr, count, 4);
    put(&mut info, 2 * call.arch.ptr + 4, count, 4);
    info[header_size as usize..].copy_from_slice(&name);
    let query = Query {
        output,
        length,
        returned,
        exact: false,
        store: ReturnLength::Always,
    };
    let result = finish_query(uc, &query, &info, None)?;
    return Reply::value(result, details);
}

pub fn nt_raise_hard_error(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let [status, count, mask, parameters_address] = *args;
    let mut parameters = Vec::new();
    for index in 0..count.min(8) {
        if mask & (1 << index) != 0 {
            let descriptor = read_ptr(uc, call.arch, parameters_address + index * call.arch.ptr)?;
            parameters.push(Value::from(read_unicode_string(
                uc, call.arch, descriptor, 16384,
            )?));
        }
    }
    let details = to_object(
        json!({ "guest_hard_error": true, "status": status, "unicode_parameters": parameters }),
    );
    return Ok(Reply {
        result: ApiResult::HardError,
        details,
    });
}

pub fn nt_create_section(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let [output, _, object_attributes, maximum_size] = *args;
    let protection = call.stack_dword(uc, 4)?;
    let attributes = call.stack_dword(uc, 5)?;
    let file_handle = call.stack_slot(uc, 6)?;
    let mut details = to_object(
        json!({ "section_attributes": attributes, "file_handle": file_handle, "protection": protection, "maximum_size_address": hex(maximum_size) }),
    );
    let Ok(size) = read_u64_if_set(uc, maximum_size) else {
        return Reply::value(STATUS_ACCESS_VIOLATION, details);
    };
    details.insert("maximum_size".to_string(), size.into());
    if !writable_range(uc, output, call.arch.ptr) {
        return Reply::value(STATUS_ACCESS_VIOLATION, details);
    }
    let handle = if file_handle == 0 {
        let request = [object_attributes, protection, attributes, size];
        match bit32::section::create_pagefile_section(uc, call, request)? {
            Ok(handle) => handle,
            Err(result) => return Ok(Reply { result, details }),
        }
    } else {
        let section = uc
            .data_mut()
            .process
            .files
            .section(file_handle, attributes)?;
        let Some(handle) = section else {
            return Reply::value(STATUS_INVALID_HANDLE, details);
        };
        handle
    };
    write_ptr_if_set(uc, call.arch, output, handle)?;
    details.insert("section_handle".to_string(), handle.into());
    return Reply::value(0, details);
}

pub fn map_file_view(
    uc: &mut Engine,
    handle: u64,
    offset: u64,
    size: u64,
) -> Result<(u64, u64, Object)> {
    let (view, data) = uc
        .data_mut()
        .process
        .files
        .prepare_view(handle, offset, size)?;
    uc.mem_map(view.base, view.size, Permission::ALL)?;
    uc.mem_write(view.base, &data)?;
    let details = to_object(json!({ "size": view.size, "name": view.name, "image": view.image }));
    let (base, size) = (view.base, view.size);
    uc.data_mut().process.files.add_view(view);
    return Ok((base, size, details));
}

pub fn nt_map_view_of_section(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let [handle, _, base_pointer, _] = *args;
    if let Some(reply) = bit32::section::map_pagefile_view(uc, call, args)? {
        return Ok(reply);
    }
    match uc.data().process.files.handles.get(&handle) {
        Some(Handle::Section { .. }) => {}
        Some(_) => return Reply::status(STATUS_OBJECT_TYPE_MISMATCH),
        None => return Reply::status(STATUS_INVALID_HANDLE),
    }
    if read_ptr(uc, call.arch, base_pointer)? != 0 {
        return Err(error(if call.arch.bits == 32 {
            "invalid address file view"
        } else {
            "fixed address file views not supported"
        }));
    }
    let offset_pointer = call.stack_slot(uc, 5)?;
    let size_pointer = call.stack_slot(uc, 6)?;
    let offset = read_u64_if_set(uc, offset_pointer)?;
    let size = if size_pointer != 0 {
        read_ptr(uc, call.arch, size_pointer)?
    } else {
        0
    };
    let (view, view_size, details) = map_file_view(uc, handle, offset, size)?;
    write_region(uc, call, (base_pointer, size_pointer), (view, view_size))?;
    return Reply::value(0, details);
}

/// The 64-bit ntdll, which the catalog folder has beside the 32-bit one.
fn native_ntdll(uc: &Engine) -> Result<Option<Handle>> {
    let Ok(data) = fs::read(uc.data().catalog.directory.join(NTDLL)) else {
        return Ok(None);
    };
    return Ok(Some(Handle::Section {
        name: NTDLL.to_string(),
        data: Rc::new(Pe::parse(data)?.memory_image()?),
        image: true,
    }));
}

pub fn nt_open_section(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let [output, _, attributes, _] = *args;
    let requested = call
        .object_name_pointer(uc, attributes)
        .and_then(|name| read_unicode_bytes(uc, call.arch, name, usize::MAX));
    let Ok(bytes) = requested else {
        return Reply::status(STATUS_ACCESS_VIOLATION);
    };
    let Some(requested) = decode_utf16_strict(&bytes) else {
        return Err(error("invalid utf 16 section name"));
    };
    let details = to_object(json!({ "requested_section": requested }));
    // On 64-bit Windows this name has the 64-bit file for 32-bit processes as
    // well. Theirs is under a name of its own.
    let native = match requested.to_lowercase().as_str() {
        r"\knowndlls\ntdll.dll" => is_wow64(uc),
        r"\knowndlls32\ntdll.dll" if is_wow64(uc) => false,
        _ => return Reply::value(STATUS_ACCESS_DENIED, details),
    };
    if !writable_range(uc, output, call.arch.ptr) {
        return Reply::value(STATUS_ACCESS_VIOLATION, details);
    }
    let section = if native { native_ntdll(uc)? } else { None };
    let files = &mut uc.data_mut().process.files;
    let handle = match section {
        Some(section) => Some(files.add_handle(section)),
        None => files.image_section(NTDLL)?,
    };
    let Some(handle) = handle else {
        return Reply::value(STATUS_OBJECT_NAME_NOT_FOUND, details);
    };
    write_ptr_if_set(uc, call.arch, output, handle)?;
    return Reply::value(0, details);
}

fn thread_information_blob(uc: &Engine, call: &Call, class: u64) -> Option<Vec<u8>> {
    let tracer = uc.data();
    let ptr = call.arch.ptr;
    return match class {
        0 => {
            let mut info = vec![0u8; (5 * ptr + 8) as usize];
            put(&mut info, 0, 0x103, 4);
            put_ptr(call, &mut info, ptr, call.arch.teb_base);
            put_ptr(call, &mut info, 2 * ptr, PROCESS_ID);
            put_ptr(call, &mut info, 3 * ptr, THREAD_ID);
            put_ptr(
                call,
                &mut info,
                4 * ptr,
                tracer.process.thread_affinity_mask,
            );
            put(&mut info, 5 * ptr, 8, 4);
            put(&mut info, 5 * ptr + 4, 8, 4);
            Some(info)
        }
        9 if call.arch.bits == 32 => {
            Some(tracer.discovery.entry_address.to_le_bytes()[..ptr as usize].to_vec())
        }
        16 if call.arch.bits == 32 => Some(vec![0; 4]),
        17 => Some(vec![u8::from(tracer.process.thread_hidden_from_debugger)]),
        _ => None,
    };
}

pub fn nt_query_information_thread(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let [handle, _, output, _] = *args;
    let (class, length) = (args.dword(1), args.dword(3));
    let mut details = to_object(
        json!({ "handle": handle, "information_class": class, "output_address": output, "output_length": length }),
    );
    let handle_error = call.handle_error(uc, handle, Target::Thread);
    if let Some(status) = handle_error.filter(|_| call.arch.bits == 32) {
        return Reply::value(status, details);
    }
    let Ok(returned) = call.stack_slot(uc, 4) else {
        return Reply::value(STATUS_ACCESS_VIOLATION, details);
    };
    details.insert("return_length_address".to_string(), returned.into());
    let Some(info) = thread_information_blob(uc, call, class) else {
        return Reply::unsupported(details);
    };
    let query = Query {
        output,
        length,
        returned,
        exact: true,
        store: if matches!(class, 9 | 16) {
            ReturnLength::Always
        } else {
            ReturnLength::Deferred
        },
    };
    let result = finish_query(uc, &query, &info, handle_error)?;
    return Reply::value(result, details);
}

fn system_basic_information(uc: &Engine, call: &Call) -> Vec<u8> {
    let mask = uc.data().process.system_affinity_mask;
    let ptr = call.arch.ptr;
    let pointers = 28u64.div_ceil(ptr) * ptr;
    let mut info = vec![0u8; ((pointers + 3 * ptr + 1).div_ceil(ptr) * ptr) as usize];
    for (index, value) in [0, 156250, PAGE_SIZE, 0x200000, 1, 0x200000, REGION_ALIGNMENT]
        .into_iter()
        .enumerate()
    {
        put(&mut info, index as u64 * 4, value, 4);
    }
    put_ptr(call, &mut info, pointers, REGION_ALIGNMENT);
    put_ptr(
        call,
        &mut info,
        pointers + ptr,
        call.arch.nt.maximum_user_address,
    );
    put_ptr(call, &mut info, pointers + 2 * ptr, mask);
    info[(pointers + 3 * ptr) as usize] = mask.count_ones() as u8;
    return info;
}

fn system_process_information(uc: &Engine, call: &Call, output: u64) -> Result<Vec<u8>> {
    let tracer = uc.data();
    let path = tracer
        .process
        .module_paths
        .get(&0)
        .cloned()
        .unwrap_or_default();
    let name = utf16_bytes(basename(&path));
    let layout = &call.arch.nt;
    let ptr = call.arch.ptr;
    let name_offset = layout.process_header_size + layout.thread_entry_size;
    let required = round_up(name_offset + name.len() as u64 + 2, 8);
    let mut info = vec![0u8; required as usize];
    put(&mut info, 4, 1, 4);
    let name_header = unicode_string_header(call.arch, name.len() as u64, output + name_offset);
    info[0x38..0x38 + name_header.len()].copy_from_slice(&name_header);
    let priority = layout.process_priority_offset;
    let process_id = round_up(priority + 4, ptr);
    put(&mut info, priority, 8, 4);
    put_ptr(call, &mut info, process_id, PROCESS_ID);
    put_ptr(call, &mut info, process_id + ptr, PARENT_ID);
    put(
        &mut info,
        process_id + 2 * ptr,
        tracer.process.files.handles.len() as u64,
        4,
    );
    let virtual_size: u64 = uc
        .mem_regions()
        .iter()
        .map(|region| region.end + 1 - region.begin)
        .sum();
    put_ptr(
        call,
        &mut info,
        layout.process_virtual_size_offset,
        virtual_size,
    );
    put_ptr(
        call,
        &mut info,
        layout.process_virtual_size_offset + ptr,
        virtual_size,
    );
    let thread_start = layout.process_header_size + layout.thread_start_offset;
    put_ptr(
        call,
        &mut info,
        thread_start,
        tracer.discovery.entry_address,
    );
    put_ptr(call, &mut info, thread_start + ptr, PROCESS_ID);
    put_ptr(call, &mut info, thread_start + 2 * ptr, THREAD_ID);
    let thread_priority = thread_start + 3 * ptr;
    put(&mut info, thread_priority, 8, 4);
    put(&mut info, thread_priority + 4, 8, 4);
    put(&mut info, thread_priority + 12, 2, 4);
    info[name_offset as usize..name_offset as usize + name.len()].copy_from_slice(&name);
    return Ok(info);
}

fn query_firmware_information(
    uc: &mut Engine,
    output: u64,
    length: u64,
    returned: u64,
) -> Result<Reply> {
    let mut details = to_object(json!({ "information_class": 0x4C, "output_length": length }));
    if length < 16 {
        return Reply::value(STATUS_INFO_LENGTH_MISMATCH, details);
    }
    let Ok(header) = uc.mem_read_as_vec(output, 16) else {
        return Reply::value(STATUS_ACCESS_VIOLATION, details);
    };
    let field = |index: usize| binary::read_u32(&header, index * 4).map(u64::from);
    let (provider, action, table, capacity) = (field(0)?, field(1)?, field(2)?, field(3)?);
    details.insert("provider_signature".to_string(), hex(provider));
    details.insert("firmware_action".to_string(), action.into());
    details.insert("table_id".to_string(), hex(table));
    details.insert("table_buffer_length".to_string(), capacity.into());
    let (data, mut result, return_length) = match (provider, action) {
        (FIRM_PROVIDER, 0) => (Vec::new(), STATUS_NOT_IMPLEMENTED, 0),
        _ => {
            let Some(data) = firmware_table(provider, action, table) else {
                return Reply::unsupported(details);
            };
            let size = 16 + data.len() as u64;
            (data, 0, size)
        }
    };
    let required = data.len() as u64;
    if result == 0 && length < 16 + required {
        result = STATUS_BUFFER_TOO_SMALL;
    }
    let write_size = if result == 0 { 16 + required } else { 16 };
    if !writable_range(uc, output, write_size)
        || (returned != 0 && !writable_range(uc, returned, 4))
    {
        return Reply::value(STATUS_ACCESS_VIOLATION, details);
    }
    uc.mem_write(output + 12, &(required as u32).to_le_bytes())?;
    if result == 0 {
        uc.mem_write(output + 16, &data)?;
    }
    write_u32_if_set(uc, returned, return_length)?;
    return Reply::value(result, details);
}

pub fn nt_query_system_information(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let [_, output, _, returned] = *args;
    let (class, length) = (args.dword(0), args.dword(2));
    let mut details = to_object(json!({ "information_class": class, "output_length": length }));
    let info = match class {
        0x4C => return query_firmware_information(uc, output, length, returned),
        0 => system_basic_information(uc, call),
        5 => {
            let info = system_process_information(uc, call, output)?;
            details.insert("required_length".to_string(), (info.len() as u64).into());
            info
        }
        0x0B => vec![0; call.arch.ptr_len()],
        0x23 => vec![0, 1],
        _ => return Reply::unsupported(details),
    };
    let query = Query {
        output,
        length,
        returned,
        exact: class == 0,
        store: ReturnLength::Always,
    };
    let result = finish_query(uc, &query, &info, None)?;
    return Reply::value(result, details);
}

pub fn is_wow64_process(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let [process, output, ..] = *args;
    if process != call.current_process() {
        return set_error(uc, ERROR_INVALID_HANDLE, 0);
    }
    if !writable_range(uc, output, 4) {
        return set_error(uc, ERROR_NOACCESS, 0);
    }
    let wow64 = is_wow64(uc);
    write_u32_if_set(uc, output, u64::from(wow64))?;
    return Reply::status(1);
}

pub fn check_remote_debugger_present(
    uc: &mut Engine,
    call: &Call,
    args: Arguments,
) -> Result<Reply> {
    let [process, output, ..] = *args;
    if process != call.current_process() {
        return set_error(uc, ERROR_INVALID_HANDLE, 0);
    }
    write_u32_if_set(uc, output, 0)?;
    return Reply::status(1);
}

pub fn get_process_affinity_mask(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let [process, process_mask, system_mask, _] = *args;
    if process != call.current_process() {
        return set_error(uc, ERROR_INVALID_HANDLE, 0);
    }
    if process_mask == 0 || system_mask == 0 {
        return set_error(uc, ERROR_INVALID_PARAMETER, 0);
    }
    let process = &uc.data().process;
    let (process_value, system_value) =
        (process.process_affinity_mask, process.system_affinity_mask);
    write_ptr_if_set(uc, call.arch, process_mask, process_value)?;
    write_ptr_if_set(uc, call.arch, system_mask, system_value)?;
    return Reply::status(1);
}

pub fn set_process_affinity_mask(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    if args[0] != call.current_process() {
        return set_error(uc, ERROR_INVALID_HANDLE, 0);
    }
    if !set_process_affinity(&mut uc.data_mut().process, args[1]) {
        return set_error(uc, ERROR_INVALID_PARAMETER, 0);
    }
    return Reply::status(1);
}

pub fn set_thread_affinity_mask(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    if call.handle_error(uc, args[0], Target::Thread).is_some() {
        return set_error(uc, ERROR_INVALID_HANDLE, 0);
    }
    let process = &mut uc.data_mut().process;
    let previous = process.thread_affinity_mask;
    if !set_thread_affinity(process, args[1]) {
        return set_error(uc, ERROR_INVALID_PARAMETER, 0);
    }
    return Reply::status(previous);
}

pub fn set_last_error(uc: &mut Engine, _call: &Call, args: Arguments) -> Result<Reply> {
    uc.data_mut().process.last_error = args.dword(0);
    return Reply::status(0);
}

pub fn handler(symbol: &str) -> Option<Handler> {
    return match symbol {
        "getversion" => entry(get_version, 0),
        "getversionexa" => entry(|uc, _, args| version_info(uc, args[0], true, false), 1),
        "getversionexw" => entry(|uc, _, args| version_info(uc, args[0], false, false), 1),
        "rtlgetversion" => entry(|uc, _, args| version_info(uc, args[0], false, true), 1),
        "getmodulehandlea" => entry(|uc, _, args| module_handle(uc, args[0], false, false), 1),
        "loadlibrarya" => entry(|uc, _, args| module_handle(uc, args[0], false, true), 1),
        "loadlibraryexa" => entry(|uc, _, args| module_handle(uc, args[0], false, true), 3),
        "getmodulehandlew" => entry(|uc, _, args| module_handle(uc, args[0], true, false), 1),
        "loadlibraryw" => entry(|uc, _, args| module_handle(uc, args[0], true, true), 1),
        "loadlibraryexw" => entry(|uc, _, args| module_handle(uc, args[0], true, true), 3),
        "getmodulefilenamea" => entry(|uc, _, args| get_module_filename(uc, args, false), 3),
        "getmodulefilenamew" => entry(|uc, _, args| get_module_filename(uc, args, true), 3),
        "getprocaddress" => entry(get_proc_address, 2),
        "getprocessheap" => entry(|_, call, _| Reply::status(call.arch.emu_heap_base), 0),
        "localalloc" | "globalalloc" => entry(local_alloc, 2),
        "localfree" | "globalfree" => entry(local_free, 1),
        "heapcreate" => entry(|uc, call, _| allocate(uc, call, HEAP_ALIGNMENT), 3),
        "heapdestroy" => entry(return_success, 1),
        "heapsetinformation" => entry(return_success, 4),
        "heapvalidate" => entry(return_success, 3),
        "heapalloc" | "rtlallocateheap" => entry(|uc, call, args| allocate(uc, call, args[2]), 3),
        "heaprealloc" | "rtlreallocateheap" => entry(heap_reallocate, 4),
        "heapsize" | "rtlsizeheap" => entry(heap_size, 3),
        "heapfree" | "rtlfreeheap" => entry(heap_free, 3),
        "virtualfree" => entry(virtual_free, 3),
        "closehandle" => entry(close_handle, 1),
        "virtualalloc" => entry(virtual_alloc, 4),
        "virtualprotect" => entry(bit32::memory::virtual_protect, 4),
        "virtualquery" => entry(virtual_query, 3),
        "ntallocatevirtualmemory" => entry(nt_allocate_virtual_memory, 6),
        "ntfreevirtualmemory" => entry(nt_free_virtual_memory, 4),
        "ntprotectvirtualmemory" => entry(bit32::memory::nt_protect_virtual_memory, 5),
        "ntsetinformationprocess" => entry(nt_set_information_process, 4),
        "ntqueryinformationprocess" => entry(nt_query_information_process, 5),
        "ntqueryvirtualmemory" => entry(nt_query_virtual_memory, 6),
        "ntsetinformationthread" => entry(nt_set_information_thread, 4),
        "ntclose" => entry(nt_close, 1),
        "ntcreatedebugobject" => entry(nt_create_debug_object, 4),
        "ntqueryobject" => entry(nt_query_object, 5),
        "ntunmapviewofsection" => entry(bit32::section::nt_unmap_view_of_section, 2),
        "ntopenfile" => entry(file::nt_open_file, 6),
        "ntcreatefile" => entry(file::nt_create_file, 11),
        "ntreadfile" => entry(file::nt_read_file, 9),
        "ntqueryinformationfile" => entry(file::nt_query_information_file, 5),
        "ntsetinformationfile" => entry(file::nt_set_information_file, 5),
        "ntqueryattributesfile" => entry(file::nt_query_attributes_file, 2),
        "ntopenthread" => entry(bit32::thread::nt_open_thread, 4),
        "ntraiseharderror" => entry(nt_raise_hard_error, 6),
        "ntcreatesection" => entry(nt_create_section, 7),
        "ntmapviewofsection" => entry(nt_map_view_of_section, 10),
        "ntopensection" => entry(nt_open_section, 3),
        "ntqueryinformationthread" => entry(nt_query_information_thread, 5),
        "ntquerysysteminformation" => entry(nt_query_system_information, 4),
        "enumsystemfirmwaretables" => entry(bit32::system::enum_system_firmware_tables, 3),
        "getsystemfirmwaretable" => entry(bit32::system::get_system_firmware_table, 4),
        "getcurrentprocess" => entry(|_, call, _| Reply::status(call.current_process()), 0),
        "iswow64process" => entry(is_wow64_process, 2),
        "getprocessaffinitymask" => entry(get_process_affinity_mask, 3),
        "getcurrentthread" => entry(|_, call, _| Reply::status(call.current_thread()), 0),
        "setprocessaffinitymask" => entry(set_process_affinity_mask, 2),
        "setthreadaffinitymask" => entry(set_thread_affinity_mask, 2),
        "getcurrentprocessid" => entry(|_, _, _| Reply::status(PROCESS_ID), 0),
        "getcurrentthreadid" => entry(|_, _, _| Reply::status(THREAD_ID), 0),
        "freelibrary"
        | "disablethreadlibrarycalls"
        | "freeenvironmentstringsa"
        | "freeenvironmentstringsw"
        | "deletecriticalsection"
        | "entercriticalsection"
        | "leavecriticalsection"
        | "tryentercriticalsection"
        | "initializecriticalsection"
        | "initializesrwlock"
        | "releasesrwlockshared"
        | "acquiresrwlockshared"
        | "releasesrwlockexclusive"
        | "acquiresrwlockexclusive"
        | "tryacquiresrwlockexclusive"
        | "initializeconditionvariable"
        | "wakeconditionvariable"
        | "wakeallconditionvariable" => entry(return_success, 1),
        "initializecriticalsectionandspincount" => entry(return_success, 2),
        "initializecriticalsectionex" => entry(return_success, 3),
        // The native names return a status.
        "rtldeletecriticalsection"
        | "rtlentercriticalsection"
        | "rtlleavecriticalsection"
        | "rtlinitializecriticalsection"
        | "rtlinitializesrwlock"
        | "rtlreleasesrwlockshared"
        | "rtlacquiresrwlockshared"
        | "rtlreleasesrwlockexclusive"
        | "rtlacquiresrwlockexclusive"
        | "rtlinitializeconditionvariable"
        | "rtlwakeconditionvariable"
        | "rtlwakeallconditionvariable" => entry(return_zero, 1),
        "rtlinitializecriticalsectionandspincount" => entry(return_zero, 2),
        "rtlinitializecriticalsectionex" => entry(return_zero, 3),
        "setlasterror" => entry(set_last_error, 1),
        "getlasterror" => entry(|uc, _, _| Reply::status(uc.data().process.last_error), 0),
        "isdebuggerpresent" => entry(return_zero, 0),
        "checkremotedebuggerpresent" => entry(check_remote_debugger_present, 2),
        _ => startup::handler(symbol)
            .or_else(|| process::handler(symbol))
            .or_else(|| stream::handler(symbol))
            .or_else(|| resource::handler(symbol))
            .or_else(|| settings::handler(symbol))
            .or_else(|| dialog::handler(symbol)),
    };
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use super::*;
    use crate::arch::{Arch, BIT32, BIT64};
    use crate::testing::{call, engine, place};

    const PLATFORMS: [&Arch; 2] = [&BIT64, &BIT32];
    const MEGABYTE: u64 = 0x10_0000;

    #[test]
    fn a_grown_block_keeps_its_content() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            let old = call(&mut uc, "heapalloc", &[1, 0, 8]).unwrap();
            uc.mem_write(old, b"contents").unwrap();
            let same = call(&mut uc, "heaprealloc", &[1, 0, old, 16]);
            assert_eq!(same, Some(old));
            assert_eq!(call(&mut uc, "heapsize", &[1, 0, old]), Some(16));
            assert_eq!(call(&mut uc, "heaprealloc", &[1, 0x10, old, 0x100]), Some(0));
            let new = call(&mut uc, "heaprealloc", &[1, 0, old, 0x100]).unwrap();
            assert_ne!(new, old);
            assert_eq!(uc.mem_read_as_vec(new, 8).unwrap(), b"contents");
            assert_eq!(call(&mut uc, "heaprealloc", &[1, 0, 0x1234, 8]), Some(0));
        }
    }

    #[test]
    fn a_block_that_grows_in_place_is_zero_behind_its_old_end() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            let block = call(&mut uc, "heapalloc", &[1, 0, 32]).unwrap();
            uc.mem_write(block, &[0xCC; 32]).unwrap();
            for size in [20, 32] {
                let same = call(&mut uc, "heaprealloc", &[1, 8, block, size]);
                assert_eq!(same, Some(block));
            }
            let content = uc.mem_read_as_vec(block, 32).unwrap();
            assert_eq!(content, [vec![0xCC; 20], vec![0; 12]].concat());
        }
    }

    #[test]
    fn a_block_larger_than_the_heap_gets_a_region() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            let size = 40 * MEGABYTE;
            let block = call(&mut uc, "heapalloc", &[1, 0, size]).unwrap();
            uc.mem_write(block + size - 4, b"last").unwrap();
            assert_eq!(call(&mut uc, "heapsize", &[1, 0, block]), Some(size));
            assert_eq!(call(&mut uc, "heapfree", &[1, 0, block]), Some(1));
            assert!(uc.mem_read_as_vec(block, 1).is_err());
        }
    }

    #[test]
    fn freed_blocks_are_used_again_when_the_heap_is_full() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            let mut blocks = HashSet::new();
            for _ in 0..200 {
                let block = call(&mut uc, "heapalloc", &[1, 0, MEGABYTE]).unwrap();
                assert_ne!(block, 0);
                assert_eq!(uc.mem_read_as_vec(block, 4).unwrap(), [0; 4]);
                uc.mem_write(block, b"used").unwrap();
                blocks.insert(block);
                assert_eq!(call(&mut uc, "heapfree", &[1, 0, block]), Some(1));
                assert_eq!(call(&mut uc, "heapfree", &[1, 0, block]), Some(1));
            }
            assert!(blocks.len() < 20, "{} blocks", blocks.len());
            let first = call(&mut uc, "heapalloc", &[1, 0, MEGABYTE]);
            assert_ne!(first, call(&mut uc, "heapalloc", &[1, 0, MEGABYTE]));
        }
    }

    #[test]
    fn a_missing_export_sets_the_error() {
        let mut uc = engine(&BIT64);
        let name = place(&mut uc, b"NoSuchExport\0");
        assert_eq!(call(&mut uc, "getprocaddress", &[0x1000, name]), Some(0));
        assert_eq!(uc.data().process.last_error, ERROR_PROC_NOT_FOUND);
    }

    #[test]
    fn a_short_buffer_truncates_the_module_path() {
        for (name, width) in [("getmodulefilenamea", 1), ("getmodulefilenamew", 2)] {
            let mut uc = engine(&BIT32);
            let path = "C:\\app.exe".to_string();
            uc.data_mut().process.module_paths.insert(0, path);
            let output = place(&mut uc, &[0xCC; 32]);
            assert_eq!(call(&mut uc, name, &[0, output, 4]), Some(4));
            assert_eq!(uc.data().process.last_error, ERROR_INSUFFICIENT_BUFFER);
            let text = uc.mem_read_as_vec(output, 4 * width + 1).unwrap();
            assert_eq!((text[0], text[2 * width], text[3 * width]), (b'C', b'\\', 0));
            assert_eq!(text[4 * width], 0xCC);
            // Programs enlarge the buffer for as long as the error is there.
            assert_eq!(call(&mut uc, name, &[0, output, 16]), Some(10));
            assert_eq!(uc.data().process.last_error, 0);
            assert_eq!(call(&mut uc, name, &[0, output, 0]), Some(0));
            assert_eq!(uc.data().process.last_error, ERROR_INSUFFICIENT_BUFFER);
        }
    }
}

#[cfg(test)]
mod native_tests {
    use super::*;
    use crate::arch::{Arch, BIT32, BIT64};
    use crate::guest::read_u64;
    use crate::testing::{call, engine, place, Folder};
    use crate::tracer::testing::{call_native, process};

    /// The smallest file the parser takes for a program of `arch`.
    fn program(arch: &Arch) -> Rc<Vec<u8>> {
        const FILE: u64 = 0x44;
        const OPTIONAL: u64 = FILE + 20;
        let directories = OPTIONAL + u64::from(arch.optional_size) - 16 * 8;
        let section = OPTIONAL + u64::from(arch.optional_size);
        let mut data = vec![0u8; 0x400];
        for (offset, value) in [
            (0, 0x5A4D),
            (0x3C, 0x40),
            (0x40, 0x4550),
            (FILE, u64::from(arch.machine) | 1 << 16), // one section
            (FILE + 16, arch.optional_size.into()),
            (OPTIONAL, arch.magic.into()),
            (OPTIONAL + 32, 0x1000), // section alignment
            (OPTIONAL + 36, 0x200),  // file alignment
            (OPTIONAL + 56, 0x2000), // image size
            (OPTIONAL + 60, 0x200),  // header size
            (directories - 4, 16),
            (section + 8, 0x200),
            (section + 12, 0x1000),
            (section + 16, 0x200),
            (section + 20, 0x200),
        ] {
            put(&mut data, offset, value, 4);
        }
        return Rc::new(data);
    }

    /// Opens and maps a section by name and returns the machine it is for.
    fn section_machine(uc: &mut Engine, name: &str) -> Result<u64, u64> {
        let arch = uc.data().arch;
        let text = utf16_bytes(name);
        let buffer = place(uc, &text);
        let header = unicode_string_header(arch, text.len() as u64, buffer);
        let descriptor = place(uc, &header);
        let mut attributes = vec![0u8; 6 * arch.ptr_len()];
        put(&mut attributes, 2 * arch.ptr, descriptor, arch.ptr_len());
        let attributes = place(uc, &attributes);
        let (handle, base, size) = (place(uc, &[0; 8]), place(uc, &[0; 8]), place(uc, &[0; 8]));
        let status = call(uc, "ntopensection", &[handle, 4, attributes]).unwrap();
        if status != 0 {
            return Err(status);
        }
        let handle = read_ptr(uc, arch, handle).unwrap();
        let view = [handle, arch.mask, base, 0, 0, 0, size, 1, 0, 2];
        assert_eq!(call(uc, "ntmapviewofsection", &view), Some(0));
        let headers = read_ptr(uc, arch, base).unwrap() + 0x44;
        return Ok(read_u32(uc, headers).unwrap() & 0xFFFF);
    }

    #[test]
    fn a_wow64_process_finds_both_copies_of_ntdll() {
        let folder = Folder::new("ntdll");
        std::fs::write(folder.join(NTDLL), program(&BIT64).as_slice()).unwrap();

        let mut uc = process(&BIT32, &[]);
        let tracer = uc.data_mut();
        Rc::get_mut(&mut tracer.catalog).unwrap().directory = folder.to_path_buf();
        tracer.process.files.add_file(NTDLL, program(&BIT32));
        let (native, narrow) = (r"\KnownDlls\ntdll.dll", r"\KnownDlls32\ntdll.dll");
        assert_eq!(section_machine(&mut uc, native), Ok(BIT64.machine.into()));
        assert_eq!(section_machine(&mut uc, narrow), Ok(BIT32.machine.into()));
        let other = section_machine(&mut uc, r"\KnownDlls\other.dll");
        assert_eq!(other, Err(STATUS_ACCESS_DENIED));

        drop(folder);
        assert_eq!(section_machine(&mut uc, native), Ok(BIT32.machine.into()));

        let mut uc = engine(&BIT64);
        uc.data_mut().process.files.add_file(NTDLL, program(&BIT64));
        assert_eq!(section_machine(&mut uc, native), Ok(BIT64.machine.into()));
        let refused = section_machine(&mut uc, narrow);
        assert_eq!(refused, Err(STATUS_ACCESS_DENIED));
    }

    #[test]
    fn a_process_learns_whether_it_runs_under_wow64() {
        let query = |uc: &mut Engine, native: bool, class: u64, length: u64| {
            let output = place(uc, &[0; 16]);
            let returned = place(uc, &[0xFF; 4]);
            let process = if native { &BIT64 } else { uc.data().arch };
            let arguments = [process.mask, class, output, length, returned];
            let name = "ntqueryinformationprocess";
            let status = if native {
                call_native(uc, name, &arguments)
            } else {
                call(uc, name, &arguments)
            };
            let value = read_u64(uc, output).unwrap();
            let size = read_u32(uc, returned).unwrap();
            return (status.expect("declined"), (value, size));
        };
        let mismatch = (STATUS_INFO_LENGTH_MISMATCH, (0, 0xFFFF_FFFF));

        let mut uc = process(&BIT32, &[]);
        let peb = BIT32.peb_base;
        assert_eq!(query(&mut uc, false, 26, 4), (0, (peb, 4)));
        assert_eq!(query(&mut uc, true, 26, 8), (0, (peb, 8)));
        assert_eq!(query(&mut uc, true, 26, 4), mismatch);

        let mut uc = engine(&BIT64);
        assert_eq!(query(&mut uc, true, 26, 8), (0, (0, 8)));
        assert_eq!(query(&mut uc, true, 12, 4), (0, (0, 4)));
        assert_eq!(query(&mut uc, true, 12, 8), mismatch);
    }
}

#[cfg(test)]
mod process_tests {
    use std::rc::Rc;

    use super::*;
    use crate::arch::{Arch, BIT32, BIT64};
    use crate::catalog::{Catalog, ExportRecord};
    use crate::testing::{call, engine, place};
    use crate::windows::constants::{
        ERROR_INVALID_ADDRESS, STATUS_CONFLICTING_ADDRESSES, STATUS_MEMORY_NOT_ALLOCATED,
        STATUS_NOT_MAPPED_VIEW, STATUS_UNABLE_TO_FREE_VM,
    };
    use crate::windows::files::FIRST_HANDLE;

    const PLATFORMS: [&Arch; 2] = [&BIT64, &BIT32];

    fn pointer(uc: &mut Engine, value: u64) -> u64 {
        return place(uc, &value.to_le_bytes());
    }

    fn pointee(uc: &Engine, address: u64) -> u64 {
        return read_ptr(uc, uc.data().arch, address).unwrap();
    }

    /// An `OBJECT_ATTRIBUTES` structure, with a name if there is one.
    fn object_attributes(uc: &mut Engine, name: &str) -> u64 {
        let arch = uc.data().arch;
        let mut block = vec![0u8; 6 * arch.ptr_len()];
        block[0] = block.len() as u8;
        if !name.is_empty() {
            let units = utf16_bytes(name);
            let buffer = place(uc, &units);
            let header = unicode_string_header(arch, units.len() as u64, buffer);
            let descriptor = place(uc, &header);
            arch.write_ptr(&mut block, 2 * arch.ptr_len(), descriptor)
                .unwrap();
        }
        return place(uc, &block);
    }

    #[test]
    fn addresses_at_the_end_of_a_large_module_belong_to_it() {
        for arch in PLATFORMS {
            let names: Vec<String> = (0..8000).map(|index| format!("{:060}", index)).collect();
            let names: Vec<&str> = names.iter().map(String::as_str).collect();
            let mut catalog = Catalog::empty(arch);
            catalog
                .modules
                .insert("qt6core.dll".to_string(), exports(&names));
            let mut uc = engine(arch);
            uc.data_mut().catalog = Rc::new(catalog);
            let name = place(&mut uc, b"Qt6Core.dll\0");
            let module = call(&mut uc, "loadlibrarya", &[name]).unwrap();
            let last = place(&mut uc, names[7999].as_bytes());
            let function = call(&mut uc, "getprocaddress", &[module, last]).unwrap();
            assert!(function > module + arch.emu_module_size);
            assert_eq!(module_at(&uc, function), Some(module));
            assert_eq!(module_at(&uc, module + arch.emu_module_stride), None);
        }
    }

    #[test]
    fn native_calls_allocate_and_free_blocks() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            let wanted = 0x3456_0000;
            let (base, size) = (pointer(&mut uc, wanted), pointer(&mut uc, 0x1234));
            let request = [arch.mask, base, 0, size, 0x3000, 4];
            assert_eq!(
                call(&mut uc, "ntallocatevirtualmemory", &request),
                Some(0)
            );
            assert_eq!((pointee(&uc, base), pointee(&uc, size)), (wanted, 0x2000));
            uc.mem_write(wanted + 0x1FFC, b"last").unwrap();
            let release = [arch.mask, base, size, MEM_RELEASE.into()];
            write_ptr_if_set(&mut uc, arch, size, 0).unwrap();
            assert_eq!(call(&mut uc, "ntfreevirtualmemory", &release), Some(0));
            assert_eq!(pointee(&uc, size), 0x2000);
            assert!(uc.mem_read_as_vec(wanted, 1).is_err());
            assert_eq!(
                call(&mut uc, "ntfreevirtualmemory", &release),
                Some(STATUS_MEMORY_NOT_ALLOCATED)
            );
            write_ptr_if_set(&mut uc, arch, base, 0).unwrap();
            write_ptr_if_set(&mut uc, arch, size, 0x1000).unwrap();
            let below_2_gb = [arch.mask, base, 1, size, 0x3000, 4];
            assert_eq!(
                call(&mut uc, "ntallocatevirtualmemory", &below_2_gb),
                Some(0)
            );
            assert!((1..0x8000_0000).contains(&pointee(&uc, base)));
        }
    }

    #[test]
    fn a_loader_gets_blocks_that_can_hold_an_image() {
        for (arch, native) in [(&BIT64, false), (&BIT64, true), (&BIT32, false)] {
            let mut uc = engine(arch);
            uc.data_mut().discovery.loader = true;
            for size in [0x12E37, 0x3000] {
                let block = if native {
                    let (base, length) = (pointer(&mut uc, 0), pointer(&mut uc, size));
                    let request = [arch.mask, base, 0, length, 0x3000, 0x40];
                    assert_eq!(
                        call(&mut uc, "ntallocatevirtualmemory", &request),
                        Some(0)
                    );
                    pointee(&uc, base)
                } else {
                    call(&mut uc, "virtualalloc", &[0, size, 0x3000, 0x40]).unwrap()
                };
                assert_eq!(block % REGION_ALIGNMENT, 0);
                let rounded = round_up(size, PAGE_SIZE);
                assert_eq!(uc.data().allocation_at(block), Some((block, rounded)));
            }
        }
    }

    #[test]
    fn blocks_from_the_heap_are_aligned_like_any_other() {
        let mut uc = engine(&BIT64);
        place(&mut uc, &[1]);
        let mut blocks = Vec::new();
        for size in [0x123, 0x1000] {
            let block = call(&mut uc, "virtualalloc", &[0, size, 0x2000, 4]).unwrap();
            assert_eq!(block % REGION_ALIGNMENT, 0);
            assert_eq!(uc.data().allocation_at(block), None);
            assert_eq!(uc.data().process.heap_allocations[&block], 0x1000);
            blocks.push(block);
        }
        let commit = [blocks[0] + 0x10, 0x10, 0x1000, 4];
        assert_eq!(call(&mut uc, "virtualalloc", &commit), Some(blocks[0]));
        assert_ne!(blocks[0], blocks[1]);
    }

    #[test]
    fn a_block_from_the_heap_is_queried_like_any_other() {
        let mut uc = engine(&BIT64);
        let block = call(&mut uc, "virtualalloc", &[0, 0x2345, 0x3000, 4]).unwrap();
        call(&mut uc, "virtualalloc", &[0, 0x1000, 0x3000, 4]).unwrap();
        assert_eq!(uc.data().allocation_at(block), None);
        let info = place(&mut uc, &[0; 48]);
        let query = [block + 0x1234, info, 48];
        assert_eq!(call(&mut uc, "virtualquery", &query), Some(48));
        let field = |offset| pointee(&uc, info + offset);
        assert_eq!((field(0), field(8)), (block + 0x1000, block));
        assert_eq!(field(24), 0x2000);
    }

    /// The answers are those of Windows 11 for the same requests.
    #[test]
    fn freeing_memory_fails_where_windows_fails() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            let block = call(&mut uc, "virtualalloc", &[0, 0x2000, 0x3000, 4]).unwrap();
            let release = u64::from(MEM_RELEASE);
            for (request, error) in [
                ([0x2345_0000, 0, release], ERROR_INVALID_ADDRESS),
                ([0, 0, release], ERROR_INVALID_ADDRESS),
                ([block, 0x2000, release], ERROR_INVALID_PARAMETER),
                ([block, 0, release | 0x4000], ERROR_INVALID_PARAMETER),
                ([block + 0x1000, 0, release], ERROR_INVALID_ADDRESS),
            ] {
                uc.data_mut().process.last_error = 0;
                let freed = call(&mut uc, "virtualfree", &request);
                let answer = (freed, uc.data().process.last_error);
                assert_eq!(answer, (Some(0), error), "{} {:x?}", arch.bits, request);
            }
            let decommit = [block + 0x1000, 0x1000, 0x4000];
            assert_eq!(call(&mut uc, "virtualfree", &decommit), Some(1));
            assert_eq!(call(&mut uc, "virtualfree", &[block, 0, release]), Some(1));
            assert_eq!(call(&mut uc, "virtualfree", &[block, 0, release]), Some(0));
            assert_eq!(uc.data().process.last_error, ERROR_INVALID_ADDRESS);
        }
    }

    #[test]
    fn a_block_from_the_heap_is_freed_natively() {
        let mut uc = engine(&BIT64);
        let (base, size) = (pointer(&mut uc, 0), pointer(&mut uc, 0x1234));
        let request = [BIT64.mask, base, 0, size, 0x3000, 4];
        assert_eq!(call(&mut uc, "ntallocatevirtualmemory", &request), Some(0));
        let block = pointee(&uc, base);
        assert!(uc.data().process.heap_allocations.contains_key(&block));
        for (length, flags, answer, freed) in [
            (0x1000, 0x4000, 0, 0x1000),
            (0x3000, 0x8000, STATUS_UNABLE_TO_FREE_VM, 0x3000),
            (0, 0x8000, 0, 0x2000),
            (0, 0x8000, STATUS_MEMORY_NOT_ALLOCATED, 0),
        ] {
            write_ptr_if_set(&mut uc, &BIT64, size, length).unwrap();
            let free = [BIT64.mask, base, size, flags];
            assert_eq!(call(&mut uc, "ntfreevirtualmemory", &free), Some(answer));
            assert_eq!(pointee(&uc, size), freed);
        }
        assert!(!uc.data().process.heap_allocations.contains_key(&block));
    }

    #[test]
    fn free_memory_is_not_accessible() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            let info = place(&mut uc, &[0xCC; 48]);
            let size = arch.nt.memory_basic_information_size;
            let query = [0x3456_7123, info, size];
            assert_eq!(call(&mut uc, "virtualquery", &query), Some(size));
            let field = |offset| read_u32(&uc, info + offset * arch.ptr).unwrap();
            assert_eq!(field(0), 0x3456_7000);
            assert_eq!((field(1), field(2)), (0, 0));
            assert_eq!(field(4), u64::from(MEM_FREE));
            let protection = read_u32(&uc, info + 4 * arch.ptr + 4).unwrap();
            assert_eq!(protection, u64::from(PAGE_NOACCESS));
            assert_eq!(read_u32(&uc, info + 4 * arch.ptr + 8).unwrap(), 0);
        }
    }

    #[test]
    fn an_export_is_only_found_by_its_exact_name() {
        let mut catalog = Catalog::empty(&BIT64);
        let records = exports(&["_Exit", "_exit", "Sleep"]);
        catalog.modules.insert("ucrtbase.dll".to_string(), records);
        let mut uc = engine(&BIT64);
        uc.data_mut().catalog = Rc::new(catalog);
        load_emu_module(&mut uc, "ucrtbase.dll").unwrap();
        let base = uc.data().process.module_bases["ucrtbase.dll"];
        for (name, found) in [("_Exit", true), ("_exit", true), ("sleep", false)] {
            let text = place(&mut uc, format!("{}\0", name).as_bytes());
            let address = call(&mut uc, "getprocaddress", &[base, text]).unwrap();
            let target = uc.data().imports.targets.get(&address);
            let label = target.map(|target| target.key.1.to_string());
            assert_eq!(label, found.then(|| name.to_string()));
        }
        assert_eq!(uc.data().process.last_error, ERROR_PROC_NOT_FOUND);
    }

    /// Hooking libraries look whether the function they get can run.
    #[test]
    fn functions_of_a_library_are_executable() {
        for arch in PLATFORMS {
            let mut catalog = Catalog::empty(arch);
            let records = exports(&["Sleep"]);
            catalog.modules.insert("kernel32.dll".to_string(), records);
            let mut uc = engine(arch);
            uc.data_mut().catalog = Rc::new(catalog);
            load_emu_module(&mut uc, "kernel32.dll").unwrap();
            let base = uc.data().process.module_bases["kernel32.dll"];
            // What the tracer does to notice calls into a library.
            let hidden = Permission::READ | Permission::WRITE;
            let mapped = module_size(&uc, base).unwrap();
            uc.mem_protect(base, mapped, hidden).unwrap();

            let name = place(&mut uc, b"Sleep\0");
            let function = call(&mut uc, "getprocaddress", &[base, name]).unwrap();
            let size = arch.nt.memory_basic_information_size;
            let info = place(&mut uc, &vec![0; size as usize]);
            let query = [function, info, size];
            assert_eq!(call(&mut uc, "virtualquery", &query), Some(size));
            assert_eq!(pointee(&uc, info + arch.ptr), base);
            let field = |offset| read_u32(&uc, info + offset).unwrap();
            assert_eq!(field(2 * arch.ptr), 0x80);
            assert_eq!(field(4 * arch.ptr + 4), 0x20);
            assert_eq!(field(4 * arch.ptr + 8), u64::from(MEM_IMAGE));
        }
    }

    #[test]
    fn the_native_version_call_does_not_need_a_size() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            for size in [0u32, 276, 284, u32::MAX] {
                let mut block = [0xCCu8; 288];
                block[..4].copy_from_slice(&size.to_le_bytes());
                let info = place(&mut uc, &block);
                assert_eq!(call(&mut uc, "rtlgetversion", &[info]), Some(0));
                let written = uc.mem_read_as_vec(info, 288).unwrap();
                assert_eq!(binary::read_u32(&written, 0).unwrap(), size);
                assert_eq!(binary::read_u32(&written, 4).unwrap(), 10);
                assert_eq!(binary::read_u32(&written, 12).unwrap(), 26200);
                assert_eq!(&written[20..24], &[0, 0, 0xCC, 0xCC]);
                let product = if size == 284 { 1 } else { 0xCC };
                assert_eq!(written[282], product);
                assert_eq!(&written[284..], &[0xCC; 4]);
            }
            let info = place(&mut uc, &[0; 288]);
            assert_eq!(call(&mut uc, "getversionexw", &[info]), Some(0));
            assert_eq!(uc.data().process.last_error, ERROR_INSUFFICIENT_BUFFER);
        }
    }

    #[test]
    fn a_commit_leaves_the_traced_image_alone() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            let base = 0x3456_0000;
            let request = [base, 0x2000, 0x3000, 0x40];
            assert_eq!(call(&mut uc, "virtualalloc", &request), Some(base));
            // The tracer took over the first page as part of an image.
            uc.data_mut().process.image_start = base;
            uc.data_mut().process.image_end = base + 0x1000;
            for (page, protection) in [(base, 0x40), (base + 0x1000, 0x02)] {
                let again = [page, 0x1000, 0x1000, 2];
                assert_eq!(call(&mut uc, "virtualalloc", &again), Some(page));
                assert_eq!(uc.data().memory().query(page).unwrap().protect, protection);
            }
        }
    }

    /// The answers are those of Windows 11 for the same requests.
    #[test]
    fn memory_that_is_not_there_cannot_be_protected() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            let block = call(&mut uc, "virtualalloc", &[0x3456_0000, 0x1000, 0x3000, 4]).unwrap();
            let release = [block, 0, MEM_RELEASE.into()];
            assert_eq!(call(&mut uc, "virtualfree", &release), Some(1));
            let old = place(&mut uc, &[0xCC; 4]);
            for address in [0, block] {
                uc.data_mut().process.last_error = 0;
                let protect = [address, 0x1000, 0x40, old];
                assert_eq!(call(&mut uc, "virtualprotect", &protect), Some(0));
                assert_eq!(uc.data().process.last_error, ERROR_INVALID_ADDRESS);
                let (start, size) = (pointer(&mut uc, address), pointer(&mut uc, 0x1000));
                let native = [arch.mask, start, size, 0x40, old];
                let status = call(&mut uc, "ntprotectvirtualmemory", &native);
                assert_eq!(status, Some(STATUS_CONFLICTING_ADDRESSES));
            }
        }
    }

    #[test]
    fn protection_changes_report_the_old_value() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            let base = 0x3456_0000;
            let request = [base, 0x2000, 0x3000, 4];
            assert_eq!(call(&mut uc, "virtualalloc", &request), Some(base));
            let old = place(&mut uc, &[0xCC; 4]);
            let protect = [base, 0x1000, 2, old];
            assert_eq!(call(&mut uc, "virtualprotect", &protect), Some(1));
            assert_eq!(read_u32(&uc, old).unwrap(), 4);
            let (start, size) = (pointer(&mut uc, base), pointer(&mut uc, 0x1000));
            let native = [arch.mask, start, size, 0x20, old];
            assert_eq!(
                call(&mut uc, "ntprotectvirtualmemory", &native),
                Some(0)
            );
            assert_eq!(read_u32(&uc, old).unwrap(), 2);
            let nowhere = [base, 0x1000, 4, 0];
            assert_eq!(call(&mut uc, "virtualprotect", &nowhere), Some(0));
            assert_eq!(uc.data().process.last_error, ERROR_NOACCESS);
            assert_eq!(uc.data().memory().query(base).unwrap().protect, 0x20);
        }
    }

    #[test]
    fn a_32_bit_process_gets_low_addresses_through_the_64_bit_gate() {
        let mut uc = engine(&BIT32);
        let (base, size) = (pointer(&mut uc, 0), pointer(&mut uc, 0x1000));
        let arguments: Vec<u8> = [BIT64.mask, base, 0, size, 0x3000, 4]
            .iter()
            .flat_map(|value: &u64| value.to_le_bytes())
            .collect();
        let gate = Call {
            arch: &BIT64,
            argument_base: Some(place(&mut uc, &arguments)),
        };
        let handler = bit32::handler("ntallocatevirtualmemory");
        let reply = crate::api::emulate_import(&mut uc, handler, None, gate).unwrap();
        assert_eq!(reply.result.value(), Some(0));
        let address = read_ptr(&uc, &BIT64, base).unwrap();
        assert!(address != 0 && address < BIT32.user_top, "{:x}", address);
    }

    #[test]
    fn views_of_a_pagefile_section_share_their_memory() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            let (handle, length) = (pointer(&mut uc, 0), place(&mut uc, &0x5123u64.to_le_bytes()));
            let create = [handle, 0xF001F, 0, length, 0x40, 0x800_0000, 0];
            assert_eq!(call(&mut uc, "ntcreatesection", &create), Some(0));
            let section = pointee(&uc, handle);
            let mut views = Vec::new();
            for _ in 0..2 {
                let (base, size) = (pointer(&mut uc, 0), pointer(&mut uc, 0));
                let map = [section, arch.mask, base, 0, 0, 0, size, 2, 0, 0x40];
                assert_eq!(call(&mut uc, "ntmapviewofsection", &map), Some(0));
                assert_eq!(pointee(&uc, size), 0x6000);
                views.push(pointee(&uc, base));
            }
            uc.mem_write(views[0] + 0x100, b"shared").unwrap();
            assert_eq!(uc.mem_read_as_vec(views[1] + 0x100, 6).unwrap(), b"shared");
            assert_eq!(
                uc.data().allocation_at(views[1] + 0x100),
                Some((views[1], 0x6000))
            );
            let free = [views[0], 0, MEM_RELEASE.into()];
            assert_eq!(call(&mut uc, "virtualfree", &free), Some(0));
            assert_eq!(uc.data().process.last_error, ERROR_INVALID_PARAMETER);

            // A commit cannot give a view more access than it was mapped with.
            let (base, size) = (pointer(&mut uc, 0), pointer(&mut uc, 0));
            let map = [section, arch.mask, base, 0, 0, 0, size, 2, 0, 2];
            assert_eq!(call(&mut uc, "ntmapviewofsection", &map), Some(0));
            let view = pointee(&uc, base);
            for (protection, answer) in [(2, view), (4, 0)] {
                let commit = [view, 0x1000, 0x1000, protection];
                assert_eq!(call(&mut uc, "virtualalloc", &commit), Some(answer));
            }
            assert_eq!(uc.data().process.last_error, ERROR_INVALID_PARAMETER);
            let unmap = [arch.mask, views[0] + 0x1234];
            assert_eq!(call(&mut uc, "ntunmapviewofsection", &unmap), Some(0));
            assert!(uc.mem_read_as_vec(views[0], 1).is_err());
            assert_eq!(
                call(&mut uc, "ntunmapviewofsection", &unmap),
                Some(STATUS_NOT_MAPPED_VIEW)
            );
        }
    }

    /// The answers are those of Windows 11 for the same arguments.
    #[test]
    fn mistakes_of_the_caller_do_not_end_the_run() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            let (base, size) = (pointer(&mut uc, 0), pointer(&mut uc, 0));
            let output = pointer(&mut uc, 0);
            let create = [output, 0x1F000F, 0, 1];
            assert_eq!(call(&mut uc, "ntcreatedebugobject", &create), Some(0));
            for (handle, answer) in [
                (0x1234, STATUS_INVALID_HANDLE),
                (pointee(&uc, output), STATUS_OBJECT_TYPE_MISMATCH),
            ] {
                let map = [handle, arch.mask, base, 0, 0, 0, size, 1, 0, 2];
                let status = call(&mut uc, "ntmapviewofsection", &map);
                assert_eq!(status, Some(answer));
            }
            let length = arch.nt.memory_basic_information_size;
            let native = [arch.mask, base, 0, 0x10, length, 0];
            let status = call(&mut uc, "ntqueryvirtualmemory", &native);
            assert_eq!(status, Some(STATUS_ACCESS_VIOLATION));
            let query = [base, 0x10, length];
            assert_eq!(call(&mut uc, "virtualquery", &query), Some(0));
            assert_eq!(uc.data().process.last_error, ERROR_NOACCESS);
        }
    }

    #[test]
    fn native_file_calls_read_a_known_file() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            let content = Rc::new((0..=255u8).collect::<Vec<_>>());
            uc.data_mut().process.files.add_file("app.exe", content);
            let known = object_attributes(&mut uc, "\\??\\C:\\files\\App.exe");
            let (handle, status) = (pointer(&mut uc, 0), place(&mut uc, &[0xCC; 16]));
            let open = [handle, 0x120089, known, status, 7, 0x20];
            assert_eq!(call(&mut uc, "ntopenfile", &open), Some(0));
            assert_eq!(pointee(&uc, status + arch.ptr), 1);
            let create = [handle, 0x120089, known, status, 0, 0x80, 7, 1, 0x20, 0, 0];
            assert_eq!(call(&mut uc, "ntcreatefile", &create), Some(0));
            let file = pointee(&uc, handle);
            let output = place(&mut uc, &[0; 24]);
            let read = [file, 0, 0, 0, status, output, 4, 0, 0];
            for expected in [[0, 1, 2, 3], [4, 5, 6, 7]] {
                assert_eq!(call(&mut uc, "ntreadfile", &read), Some(0));
                assert_eq!(uc.mem_read_as_vec(output, 4).unwrap(), expected);
            }
            let standard = [file, status, output, 24, 5];
            assert_eq!(
                call(&mut uc, "ntqueryinformationfile", &standard),
                Some(0)
            );
            assert_eq!(read_u64_if_set(&uc, output + 8).unwrap(), 256);
            let missing = object_attributes(&mut uc, "\\??\\C:\\files\\other.exe");
            assert_eq!(
                call(&mut uc, "ntqueryattributesfile", &[missing, output]),
                Some(STATUS_OBJECT_NAME_NOT_FOUND)
            );
        }
    }

    /// The answers are those of Windows 11 for the same handles.
    #[test]
    fn handles_every_process_has_can_be_closed() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            let output = call(&mut uc, "getstdhandle", &[0xFFFF_FFF5]).unwrap();
            // The process, the thread and up to three tokens.
            for handle in [arch.mask, arch.mask - 1, arch.mask - 5, output] {
                assert_eq!(call(&mut uc, "closehandle", &[handle]), Some(1));
                assert_eq!(call(&mut uc, "ntclose", &[handle]), Some(0));
            }
            for handle in [0, arch.mask - 6, 0x1234] {
                assert_eq!(call(&mut uc, "closehandle", &[handle]), Some(0));
                let status = call(&mut uc, "ntclose", &[handle]);
                assert_eq!(status, Some(STATUS_INVALID_HANDLE));
            }
        }
    }

    #[test]
    fn an_opened_thread_can_be_queried() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            let unnamed = object_attributes(&mut uc, "");
            let mut client = vec![0u8; 2 * arch.ptr_len()];
            arch.write_ptr(&mut client, arch.ptr_len(), THREAD_ID)
                .unwrap();
            let (client, handle) = (place(&mut uc, &client), pointer(&mut uc, 0));
            let open = [handle, 0x1F_FFFF, unnamed, client];
            assert_eq!(call(&mut uc, "ntopenthread", &open), Some(0));
            let size = 5 * arch.ptr + 8;
            let output = place(&mut uc, &vec![0; size as usize]);
            let mut query = |thread| {
                let arguments = [thread, 0, output, size, 0];
                return call(&mut uc, "ntqueryinformationthread", &arguments);
            };
            assert_eq!(query(arch.mask - 1), Some(0));
            assert_eq!(query(FIRST_HANDLE), Some(0));
            assert_eq!(query(arch.mask), Some(STATUS_OBJECT_TYPE_MISMATCH));
            assert_eq!(query(0x1234), Some(STATUS_INVALID_HANDLE));
        }
    }

    #[test]
    fn system_calls_answer_both_widths() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            let needed = place(&mut uc, &[0; 4]);
            let short = [5, 0, 0, needed];
            assert_eq!(
                call(&mut uc, "ntquerysysteminformation", &short),
                Some(STATUS_INFO_LENGTH_MISMATCH)
            );
            let size = read_u32(&uc, needed).unwrap();
            let output = place(&mut uc, &vec![0; size as usize]);
            let whole = [5, output, size, needed];
            assert_eq!(
                call(&mut uc, "ntquerysysteminformation", &whole),
                Some(0)
            );
            let id = output + if arch.bits == 64 { 0x50 } else { 0x44 };
            assert_eq!(pointee(&uc, id), PROCESS_ID);
            let tables = place(&mut uc, &[0xCC; 4]);
            let list = [RSMB_PROVIDER, tables, 4];
            assert_eq!(call(&mut uc, "enumsystemfirmwaretables", &list), Some(4));
            let table = [RSMB_PROVIDER, 0, 0, 0];
            assert_ne!(call(&mut uc, "getsystemfirmwaretable", &table), Some(0));
        }
    }

    fn exports(names: &[&str]) -> Vec<ExportRecord> {
        return names
            .iter()
            .enumerate()
            .map(|(index, name)| ExportRecord {
                name: Some(name.to_string()),
                ordinal: index as u64 + 1,
                syscall: None,
            })
            .collect();
    }

    /// The names of recovered imports are those the program uses.
    #[test]
    fn the_host_of_a_loaded_api_set_is_loaded_too() {
        for arch in PLATFORMS {
            let contract = "api-ms-win-crt-heap-l1-1-0.dll";
            let mut catalog = Catalog::empty(arch);
            let records = exports(&["malloc"]);
            catalog.modules.insert("ucrtbase.dll".to_string(), records);
            let host = "ucrtbase.dll".to_string();
            catalog.api_sets.insert(contract.to_string(), host);
            let mut uc = engine(arch);
            uc.data_mut().catalog = Rc::new(catalog);
            let name = place(&mut uc, b"ucrtbase.dll\0");
            assert_eq!(call(&mut uc, "getmodulehandlea", &[name]), Some(0));
            load_emu_module(&mut uc, contract).unwrap();
            let module = call(&mut uc, "getmodulehandlea", &[name]).unwrap();
            let export = place(&mut uc, b"malloc\0");
            let function = call(&mut uc, "getprocaddress", &[module, export]).unwrap();
            let key = &uc.data().imports.targets[&function].key;
            assert_eq!(key.0, "ucrtbase.dll");
        }
    }

    #[test]
    fn an_api_set_name_stands_for_its_loaded_host() {
        for arch in PLATFORMS {
            let mut catalog = Catalog::empty(arch);
            for (module, contract) in [
                ("kernelbase.dll", "api-ms-win-core-synch-l1-2-1.dll"),
                ("user32.dll", "ext-ms-win-ntuser-window-l1-1-4.dll"),
            ] {
                catalog
                    .modules
                    .insert(module.to_string(), exports(&["WaitOnAddress"]));
                catalog
                    .api_sets
                    .insert(contract.to_string(), module.to_string());
            }
            let mut uc = engine(arch);
            uc.data_mut().catalog = Rc::new(catalog);
            load_emu_module(&mut uc, "kernelbase.dll").unwrap();

            let name = place(&mut uc, &utf16_bytes("api-ms-win-core-synch-l1-2-0\0"));
            let module = call(&mut uc, "getmodulehandlew", &[name]).unwrap();
            assert_ne!(module, 0);
            assert_eq!(call(&mut uc, "getmodulehandlew", &[name]), Some(module));
            let export = place(&mut uc, b"WaitOnAddress\0");
            let function = call(&mut uc, "getprocaddress", &[module, export]).unwrap();
            let key = &uc.data().imports.targets[&function].key;
            assert_eq!(key.0, "api-ms-win-core-synch-l1-2-0.dll");
            // Its file is that of the host, as in the lists of the loader.
            let path = place(&mut uc, &[0; 0x100]);
            call(&mut uc, "getmodulefilenamew", &[module, path, 0x80]);
            let host = "C:\\Windows\\System32\\KERNELBASE.dll";
            assert_eq!(read_utf16(&uc, path).unwrap(), host);

            let name = place(&mut uc, &utf16_bytes("ext-ms-win-ntuser-window-l1-1-0\0"));
            assert_eq!(call(&mut uc, "getmodulehandlew", &[name]), Some(0));
            assert_eq!(uc.data().process.last_error, ERROR_MOD_NOT_FOUND);
            assert_ne!(call(&mut uc, "loadlibraryw", &[name]), Some(0));
        }
    }
}
