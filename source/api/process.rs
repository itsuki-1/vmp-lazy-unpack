use serde_json::json;

use crate::api::common::{put, put_ptr, set_error};
use crate::api::{entry, ApiResult, Arguments, Call, Handler, Reply, Target};
use crate::error::Result;
use crate::guest::{read_u32, utf16_bytes, write_ptr_if_set};
use crate::report::to_object;
use crate::tracer::writes::record_host_write;
use crate::tracer::{is_mapped, mapped_end, Engine};
use crate::windows::basename;
use crate::windows::constants::{
    ERROR_BAD_LENGTH, ERROR_INVALID_HANDLE, ERROR_NOACCESS, ERROR_NO_MORE_FILES,
    ERROR_PARTIAL_COPY, PARENT_ID, PROCESS_ID, STATUS_PARTIAL_COPY, THREAD_ID,
};
use crate::windows::files::Handle;

const SYSTEM_ID: u64 = 4;
const NORMAL_PRIORITY: u64 = 8;
const THREAD_ENTRY_SIZE: u64 = 28;
const NAME_LENGTH: usize = 260;

/// Copies between the process and itself. The byte count goes to the fifth
/// argument, and `None` means that the memory is not there.
fn copy(
    uc: &mut Engine,
    call: &Call,
    source: u64,
    destination: u64,
    size: u64,
) -> Result<Option<()>> {
    // Reading makes room for all of it first, which can be terabytes.
    let is_there = mapped_end(uc, source) >= source.saturating_add(size);
    let data = is_there.then(|| uc.mem_read_as_vec(source, size as usize));
    let copied = data
        .and_then(|data| data.ok())
        .filter(|data| uc.mem_write(destination, data).is_ok());
    let count = call.stack_slot(uc, 4)?;
    write_ptr_if_set(uc, call.arch, count, copied.as_ref().map_or(0, |_| size))?;
    return Ok(copied.map(|data| record_host_write(uc, destination, &data)));
}

/// `ReadProcessMemory` and `WriteProcessMemory`, or the native calls below
/// them. The first range is in the target process, which can only be this one.
fn process_memory(
    uc: &mut Engine,
    call: &Call,
    args: Arguments,
    write: bool,
    native: bool,
) -> Result<Reply> {
    let [process, address, buffer, size] = *args;
    let details = json!({ "memory_address": address, "size": size });
    if let Some(status) = call.handle_error(uc, process, Target::Process) {
        if native {
            return Reply::value(status, to_object(details));
        }
        return set_error(uc, ERROR_INVALID_HANDLE, 0);
    }
    let (source, destination) = if write {
        (buffer, address)
    } else {
        (address, buffer)
    };
    let copied = copy(uc, call, source, destination, size)?.is_some();
    if native {
        let status = if copied { 0 } else { STATUS_PARTIAL_COPY };
        return Reply::value(status, to_object(details));
    }
    if !copied {
        // Only a target that cannot be written to has an error of its own.
        let error = if write && is_mapped(uc, buffer) {
            ERROR_NOACCESS
        } else {
            ERROR_PARTIAL_COPY
        };
        return set_error(uc, error, 0);
    }
    return Reply::value(1, to_object(details));
}

fn create_snapshot(uc: &mut Engine, _call: &Call, _args: Arguments) -> Result<Reply> {
    let handle = uc
        .data_mut()
        .process
        .files
        .add_handle(Handle::Snapshot { position: 0 });
    return Reply::status(handle);
}

/// Moves a snapshot to its first or next item and returns the item's index.
fn advance(uc: &mut Engine, handle: u64, first: bool) -> Option<usize> {
    let handles = &mut uc.data_mut().process.files.handles;
    let Some(Handle::Snapshot { position }) = handles.get_mut(&handle) else {
        return None;
    };
    if first {
        *position = 0;
    }
    let index = *position;
    *position += 1;
    return Some(index);
}

/// The process has the one thread that is being emulated.
fn thread_entry(uc: &mut Engine, args: Arguments, first: bool) -> Result<Reply> {
    let [snapshot, output, ..] = *args;
    let Some(index) = advance(uc, snapshot, first) else {
        return set_error(uc, ERROR_INVALID_HANDLE, 0);
    };
    if index != 0 {
        return set_error(uc, ERROR_NO_MORE_FILES, 0);
    }
    if read_u32(uc, output)? < THREAD_ENTRY_SIZE {
        return set_error(uc, ERROR_BAD_LENGTH, 0);
    }
    let mut info = [0u8; THREAD_ENTRY_SIZE as usize];
    let fields = [
        (0, THREAD_ENTRY_SIZE),
        (8, THREAD_ID),
        (12, PROCESS_ID),
        (16, NORMAL_PRIORITY),
    ];
    for (offset, value) in fields {
        put(&mut info, offset, value, 4);
    }
    uc.mem_write(output, &info)?;
    return Reply::status(1);
}

fn process_entry(
    uc: &mut Engine,
    call: &Call,
    args: Arguments,
    first: bool,
    wide: bool,
) -> Result<Reply> {
    let [snapshot, output, ..] = *args;
    let Some(index) = advance(uc, snapshot, first) else {
        return set_error(uc, ERROR_INVALID_HANDLE, 0);
    };
    let path = uc.data().process.module_paths.get(&0).cloned();
    let own_name = path.as_deref().map_or("", basename);
    let processes = [
        ("[System Process]", 0, 0),
        ("System", SYSTEM_ID, 0),
        ("explorer.exe", PARENT_ID, SYSTEM_ID),
        (own_name, PROCESS_ID, PARENT_ID),
    ];
    let Some(&(name, id, parent)) = processes.get(index) else {
        return set_error(uc, ERROR_NO_MORE_FILES, 0);
    };
    let ptr = call.arch.ptr;
    let (heap, module) = (8 + ptr, 8 + 2 * ptr);
    let name_offset = module + 20;
    let mut text = if wide {
        utf16_bytes(name)
    } else {
        name.bytes().collect()
    };
    let width = if wide { 2 } else { 1 };
    text.truncate((NAME_LENGTH - 1) * width);
    let end = name_offset as usize + NAME_LENGTH * width;
    let mut info = vec![0u8; end.next_multiple_of(call.arch.ptr_len())];
    let size = info.len() as u64;
    if read_u32(uc, output)? < size {
        return set_error(uc, ERROR_BAD_LENGTH, 0);
    }
    put(&mut info, 0, size, 4);
    put(&mut info, 8, id, 4);
    put_ptr(call, &mut info, heap, 0);
    put(&mut info, module + 4, 1, 4);
    put(&mut info, module + 8, parent, 4);
    put(&mut info, module + 12, NORMAL_PRIORITY, 4);
    info[name_offset as usize..][..text.len()].copy_from_slice(&text);
    uc.mem_write(output, &info)?;
    return Reply::status(1);
}

fn exit(uc: &mut Engine, call: &Call, process: u64, code: u64, native: bool) -> Result<Reply> {
    // The native call also takes 0 for every thread but this one.
    if let Some(status) = call.handle_error(uc, process, Target::Process) {
        if native {
            return Reply::status(if process == 0 { 0 } else { status });
        }
        return set_error(uc, ERROR_INVALID_HANDLE, 0);
    }
    return Ok(Reply {
        result: ApiResult::Exit,
        details: to_object(json!({ "exit_code": code })),
    });
}

/// Memory of the process itself, snapshots of what runs beside it, which
/// hooking code and debugger checks go through, and its end.
pub fn handler(symbol: &str) -> Option<Handler> {
    return match symbol {
        "readprocessmemory" => entry(
            |uc, call, args| process_memory(uc, call, args, false, false),
            5,
        ),
        "writeprocessmemory" => entry(
            |uc, call, args| process_memory(uc, call, args, true, false),
            5,
        ),
        "ntreadvirtualmemory" => entry(
            |uc, call, args| process_memory(uc, call, args, false, true),
            5,
        ),
        "ntwritevirtualmemory" => entry(
            |uc, call, args| process_memory(uc, call, args, true, true),
            5,
        ),
        "exitprocess" | "rtlexituserprocess" => entry(
            |uc, call, args| exit(uc, call, call.current_process(), args.dword(0), false),
            1,
        ),
        "terminateprocess" => entry(
            |uc, call, args| exit(uc, call, args[0], args.dword(1), false),
            2,
        ),
        "ntterminateprocess" => entry(
            |uc, call, args| exit(uc, call, args[0], args.dword(1), true),
            2,
        ),
        "flushinstructioncache" => entry(|_, _, _| Reply::status(1), 3),
        "ntflushinstructioncache" => entry(|_, _, _| Reply::status(0), 3),
        "createtoolhelp32snapshot" => entry(create_snapshot, 2),
        "thread32first" => entry(|uc, _, args| thread_entry(uc, args, true), 2),
        "thread32next" => entry(|uc, _, args| thread_entry(uc, args, false), 2),
        "process32first" => entry(
            |uc, call, args| process_entry(uc, call, args, true, false),
            2,
        ),
        "process32next" => entry(
            |uc, call, args| process_entry(uc, call, args, false, false),
            2,
        ),
        "process32firstw" => entry(
            |uc, call, args| process_entry(uc, call, args, true, true),
            2,
        ),
        "process32nextw" => entry(
            |uc, call, args| process_entry(uc, call, args, false, true),
            2,
        ),
        _ => None,
    };
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arch::{Arch, BIT32, BIT64};
    use crate::guest::{read_ptr, read_utf16};
    use crate::testing::{call, engine, place};

    const PLATFORMS: [&Arch; 2] = [&BIT64, &BIT32];

    #[test]
    fn a_copy_larger_than_the_memory_fails() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            let block = place(&mut uc, &[0; 0x20]);
            let size = (1 << 45) & arch.mask | 0xF000_0000;
            for name in ["readprocessmemory", "writeprocessmemory"] {
                let arguments = [arch.mask, block, block, size, block + 0x10];
                assert_eq!(call(&mut uc, name, &arguments), Some(0));
            }
        }
    }

    #[test]
    fn a_process_copies_its_own_memory() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            let (source, target) = (place(&mut uc, b"payload!"), place(&mut uc, &[0; 8]));
            let count = place(&mut uc, &[0; 8]);
            let write = [arch.mask, target, source, 8, count];
            assert_eq!(call(&mut uc, "writeprocessmemory", &write), Some(1));
            assert_eq!(uc.mem_read_as_vec(target, 8).unwrap(), b"payload!");
            assert_eq!(read_ptr(&uc, arch, count).unwrap(), 8);
            let read = [arch.mask, 0x10, target, 8, count];
            assert_eq!(call(&mut uc, "readprocessmemory", &read), Some(0));
            assert_eq!(uc.data().process.last_error, ERROR_PARTIAL_COPY);
            assert_eq!(read_ptr(&uc, arch, count).unwrap(), 0);
            for (from, to, error) in [
                (source, 0x10, ERROR_NOACCESS),
                (0x10, target, ERROR_PARTIAL_COPY),
            ] {
                let write = [arch.mask, to, from, 8, count];
                assert_eq!(call(&mut uc, "writeprocessmemory", &write), Some(0));
                assert_eq!(uc.data().process.last_error, error);
            }
            assert_eq!(
                call(&mut uc, "ntreadvirtualmemory", &read),
                Some(STATUS_PARTIAL_COPY)
            );
            let other = [0x999, target, source, 8, 0];
            assert_eq!(call(&mut uc, "writeprocessmemory", &other), Some(0));
            assert_eq!(uc.data().process.last_error, ERROR_INVALID_HANDLE);
        }
    }

    #[test]
    fn only_the_process_itself_can_end() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            assert_eq!(call(&mut uc, "exitprocess", &[3]), None);
            assert_eq!(call(&mut uc, "terminateprocess", &[arch.mask, 3]), None);
            assert_eq!(call(&mut uc, "terminateprocess", &[0x999, 3]), Some(0));
            assert_eq!(call(&mut uc, "ntterminateprocess", &[0, 3]), Some(0));
            assert_eq!(call(&mut uc, "ntterminateprocess", &[arch.mask, 3]), None);
        }
    }

    #[test]
    fn every_call_names_the_same_parent() {
        for (arch, size) in [(&BIT64, 568u32), (&BIT32, 556)] {
            let mut uc = engine(arch);
            let snapshot = call(&mut uc, "createtoolhelp32snapshot", &[2, 0]).unwrap();
            let mut block = vec![0; size as usize];
            block[..4].copy_from_slice(&size.to_le_bytes());
            let entry = place(&mut uc, &block);
            let mut parent = 0;
            let mut found = call(&mut uc, "process32firstw", &[snapshot, entry]);
            while found == Some(1) {
                if read_u32(&uc, entry + 8).unwrap() == PROCESS_ID {
                    parent = read_u32(&uc, entry + 16 + 2 * arch.ptr).unwrap();
                }
                found = call(&mut uc, "process32nextw", &[snapshot, entry]);
            }
            assert_ne!(parent, 0);

            let info = place(&mut uc, &[0; 0x200]);
            let query = [arch.mask, 0, info, 6 * arch.ptr, 0];
            assert_eq!(call(&mut uc, "ntqueryinformationprocess", &query), Some(0));
            let basic = read_ptr(&uc, arch, info + 5 * arch.ptr).unwrap();
            let query = [5, info, 0x200, 0];
            assert_eq!(call(&mut uc, "ntquerysysteminformation", &query), Some(0));
            let id = info + if arch.bits == 64 { 0x50 } else { 0x44 };
            let listed = read_ptr(&uc, arch, id + arch.ptr).unwrap();
            assert_eq!((basic, listed), (parent, parent));
        }
    }

    #[test]
    fn snapshots_list_the_one_thread_and_the_processes() {
        for (arch, size) in [(&BIT64, 568u32), (&BIT32, 556)] {
            let mut uc = engine(arch);
            let path = "C:\\files\\app.exe".to_string();
            uc.data_mut().process.module_paths.insert(0, path);
            let snapshot = call(&mut uc, "createtoolhelp32snapshot", &[6, 0]).unwrap();
            let thread = place(&mut uc, &28u32.to_le_bytes().repeat(8));
            assert_eq!(call(&mut uc, "thread32first", &[snapshot, thread]), Some(1));
            assert_eq!(read_u32(&uc, thread + 8).unwrap(), THREAD_ID);
            assert_eq!(call(&mut uc, "thread32next", &[snapshot, thread]), Some(0));
            assert_eq!(uc.data().process.last_error, ERROR_NO_MORE_FILES);

            let mut block = vec![0xCC; 600];
            block[..4].copy_from_slice(&size.to_le_bytes());
            let entry = place(&mut uc, &block);
            let name = u64::from(size) - 520 - if arch.bits == 64 { 4 } else { 0 };
            let mut names = Vec::new();
            let mut found = call(&mut uc, "process32firstw", &[snapshot, entry]);
            while found == Some(1) {
                names.push(read_utf16(&uc, entry + name).unwrap());
                found = call(&mut uc, "process32nextw", &[snapshot, entry]);
            }
            assert_eq!(names.last().map(String::as_str), Some("app.exe"));
            assert_eq!(names.len(), 4);
            let tail = uc.mem_read_as_vec(entry + u64::from(size), 8).unwrap();
            assert_eq!(tail, [0xCC; 8]);
        }
    }
}
