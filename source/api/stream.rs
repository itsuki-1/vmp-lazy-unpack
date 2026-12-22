use serde_json::json;

use crate::api::common::{map_file_view, set_error};
use crate::api::startup::{guest_text, is_standard_handle};
use crate::api::{entry, Arguments, Call, Handler, Reply};
use crate::error::Result;
use crate::guest::{read_u32, write_u32_if_set, write_u64_if_set};
use crate::report::to_object;
use crate::tracer::writes::record_host_write;
use crate::tracer::Engine;
use crate::windows::constants::{
    ERROR_ALREADY_EXISTS, ERROR_DISK_FULL, ERROR_FILE_EXISTS, ERROR_FILE_NOT_FOUND,
    ERROR_INVALID_ADDRESS, ERROR_INVALID_HANDLE, ERROR_INVALID_PARAMETER, ERROR_NEGATIVE_SEEK,
};
use crate::windows::files::{FileHandle, Handle};

const CREATE_NEW: u64 = 1;
const CREATE_ALWAYS: u64 = 2;
const OPEN_ALWAYS: u64 = 4;
const TRUNCATE_EXISTING: u64 = 5;

const FILE_CURRENT: u64 = 1;
const FILE_END: u64 = 2;

const INVALID_FILE_SIZE: u64 = 0xFFFF_FFFF;
const INVALID_FILE_ATTRIBUTES: u64 = 0xFFFF_FFFF;
const FILE_ATTRIBUTE_ARCHIVE: u64 = 0x20;
/// The part of the page protection argument that describes the section.
const SECTION_ATTRIBUTES: u64 = 0xFFFF_0000;

/// Opens one of the files the model knows, which are the input and ntdll, or
/// one the guest creates, which only exists in memory.
fn create_file(uc: &mut Engine, call: &Call, args: Arguments, wide: bool) -> Result<Reply> {
    let path = guest_text(uc, args[0], wide)?;
    let disposition = call.stack_dword(uc, 4)?;
    let details = to_object(json!({ "path": path, "disposition": disposition }));
    let files = &mut uc.data_mut().process.files;
    let existed = files.has_file(&path);
    let creates = matches!(disposition, CREATE_NEW | CREATE_ALWAYS | OPEN_ALWAYS);
    let error = match (existed, disposition) {
        (true, CREATE_NEW) => Some(ERROR_FILE_EXISTS),
        (false, _) if !creates => Some(ERROR_FILE_NOT_FOUND),
        _ => None,
    };
    if let Some(error) = error {
        uc.data_mut().process.last_error = error;
        return Reply::value(call.arch.mask, details);
    }
    if !existed {
        files.create(&path);
    }
    let handle = files.open(&path).unwrap_or(call.arch.mask);
    if matches!(disposition, CREATE_ALWAYS | TRUNCATE_EXISTING) {
        files.write(handle, 0, None);
    }
    uc.data_mut().process.last_error = if existed && creates {
        ERROR_ALREADY_EXISTS
    } else {
        0
    };
    return Reply::value(handle, details);
}

fn file(uc: &mut Engine, handle: u64) -> Option<&mut FileHandle> {
    return match uc.data_mut().process.files.handles.get_mut(&handle) {
        Some(Handle::File(file)) => Some(file),
        _ => None,
    };
}

/// Where a transfer starts: at the file pointer, or where an overlapped
/// structure says.
fn transfer_position(uc: &mut Engine, call: &Call, file: u64, overlapped: u64) -> Result<u64> {
    if overlapped == 0 {
        return Ok(self::file(uc, file).map_or(0, |file| file.position));
    }
    let offset = overlapped + 2 * call.arch.ptr;
    return Ok(read_u32(uc, offset)? | read_u32(uc, offset + 4)? << 32);
}

fn read_file(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let [handle, buffer, _, count] = *args;
    let overlapped = call.stack_slot(uc, 4)?;
    let position = transfer_position(uc, call, handle, overlapped)?;
    let Some(file) = file(uc, handle) else {
        return set_error(uc, ERROR_INVALID_HANDLE, 0);
    };
    let start = (position as usize).min(file.data.len());
    let end = (start + args.dword(2) as usize).min(file.data.len());
    let chunk = file.data[start..end].to_vec();
    file.position = end as u64;
    uc.mem_write(buffer, &chunk)?;
    record_host_write(uc, buffer, &chunk);
    write_u32_if_set(uc, count, chunk.len() as u64)?;
    return Reply::value(
        1,
        to_object(json!({ "position": start, "size": chunk.len() })),
    );
}

fn write_file(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let [handle, buffer, _, count] = *args;
    let size = args.dword(2);
    let details = to_object(json!({ "size": size }));
    if !is_standard_handle(uc, handle) {
        let overlapped = call.stack_slot(uc, 4)?;
        let position = transfer_position(uc, call, handle, overlapped)?;
        let data = uc.mem_read_as_vec(buffer, size as usize)?;
        let files = &mut uc.data_mut().process.files;
        if !files.write(handle, position, Some(&data)) {
            return set_error(uc, ERROR_INVALID_HANDLE, 0);
        }
    }
    write_u32_if_set(uc, count, size)?;
    return Reply::value(1, details);
}

fn file_size(uc: &mut Engine, handle: u64) -> Option<u64> {
    return file(uc, handle).map(|file| file.data.len() as u64);
}

fn get_file_size(uc: &mut Engine, _call: &Call, args: Arguments) -> Result<Reply> {
    let Some(size) = file_size(uc, args[0]) else {
        return set_error(uc, ERROR_INVALID_HANDLE, INVALID_FILE_SIZE);
    };
    write_u32_if_set(uc, args[1], size >> 32)?;
    return set_error(uc, 0, size & 0xFFFF_FFFF);
}

fn get_file_size_ex(uc: &mut Engine, _call: &Call, args: Arguments) -> Result<Reply> {
    let Some(size) = file_size(uc, args[0]) else {
        return set_error(uc, ERROR_INVALID_HANDLE, 0);
    };
    write_u64_if_set(uc, args[1], size)?;
    return Reply::status(1);
}

/// Moves the file pointer and returns where it is, or the error.
fn seek(uc: &mut Engine, handle: u64, distance: i64, method: u64) -> Result<u64, u64> {
    let file = file(uc, handle).ok_or(ERROR_INVALID_HANDLE)?;
    let start = match method {
        0 => 0,
        FILE_CURRENT => file.position,
        FILE_END => file.data.len() as u64,
        _ => return Err(ERROR_INVALID_PARAMETER),
    };
    let position = (start as i64).checked_add(distance).unwrap_or(-1);
    file.position = u64::try_from(position).map_err(|_| ERROR_NEGATIVE_SEEK)?;
    return Ok(file.position);
}

fn set_file_pointer(uc: &mut Engine, _call: &Call, args: Arguments) -> Result<Reply> {
    let (low, high_pointer, method) = (args.dword(1) as u32, args[2], args.dword(3));
    let distance = if high_pointer == 0 {
        i64::from(low as i32)
    } else {
        (read_u32(uc, high_pointer)? << 32 | u64::from(low)) as i64
    };
    return match seek(uc, args[0], distance, method) {
        Ok(position) => {
            write_u32_if_set(uc, high_pointer, position >> 32)?;
            set_error(uc, 0, position & 0xFFFF_FFFF)
        }
        Err(error) => set_error(uc, error, INVALID_FILE_SIZE),
    };
}

fn set_file_pointer_ex(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    // The distance takes two arguments in 32-bit code.
    let (distance, output, method) = if call.arch.bits == 64 {
        (args[1], args[2], args.dword(3))
    } else {
        let method = call.stack_dword(uc, 4)?;
        (args[1] | args[2] << 32, args[3], method)
    };
    return match seek(uc, args[0], distance as i64, method) {
        Ok(position) => {
            write_u64_if_set(uc, output, position)?;
            Reply::status(1)
        }
        Err(error) => set_error(uc, error, 0),
    };
}

fn set_end_of_file(uc: &mut Engine, _call: &Call, args: Arguments) -> Result<Reply> {
    let Some(position) = file(uc, args[0]).map(|file| file.position) else {
        return set_error(uc, ERROR_INVALID_HANDLE, 0);
    };
    let files = &mut uc.data_mut().process.files;
    if !files.write(args[0], position, None) {
        return set_error(uc, ERROR_DISK_FULL, 0);
    }
    return Reply::status(1);
}

fn create_file_mapping(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let protection = args.dword(2);
    let details = to_object(json!({ "file_handle": args[0], "protection": protection }));
    if args[0] == call.arch.mask {
        // memory of its own, which only the native call models
        return Reply::unsupported(details);
    }
    let process = &mut uc.data_mut().process;
    let section = process
        .files
        .section(args[0], protection & SECTION_ATTRIBUTES)?;
    let Some(handle) = section else {
        return set_error(uc, ERROR_INVALID_HANDLE, 0);
    };
    process.last_error = 0;
    return Reply::value(handle, details);
}

fn map_view_of_file(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let offset = args.dword(2) << 32 | args.dword(3);
    let size = call.stack_slot(uc, 4)?;
    let files = &uc.data().process.files;
    if !matches!(files.handles.get(&args[0]), Some(Handle::Section { .. })) {
        return set_error(uc, ERROR_INVALID_HANDLE, 0);
    }
    // Views always hold the whole file, so a part of it is a pointer into one.
    let (base, _, details) = map_file_view(uc, args[0], 0, 0)?;
    let mapped = uc
        .data()
        .process
        .files
        .view_at(base)
        .map_or(0, |view| view.size);
    if offset + size > mapped {
        return set_error(uc, ERROR_INVALID_PARAMETER, 0);
    }
    return Reply::value(base + offset, details);
}

fn unmap_view_of_file(uc: &mut Engine, _call: &Call, args: Arguments) -> Result<Reply> {
    let files = &mut uc.data_mut().process.files;
    let base = files.view_containing(args[0]).map(|view| view.base);
    let Some(view) = base.and_then(|base| files.remove_view(base)) else {
        return set_error(uc, ERROR_INVALID_ADDRESS, 0);
    };
    uc.mem_unmap(view.base, view.size)?;
    return Reply::status(1);
}

fn get_file_attributes(uc: &mut Engine, args: Arguments, wide: bool) -> Result<Reply> {
    let path = guest_text(uc, args[0], wide)?;
    let known = uc.data().process.files.has_file(&path);
    let details = to_object(json!({ "path": path }));
    if !known {
        uc.data_mut().process.last_error = ERROR_FILE_NOT_FOUND;
        return Reply::value(INVALID_FILE_ATTRIBUTES, details);
    }
    return Reply::value(FILE_ATTRIBUTE_ARCHIVE, details);
}

fn write_console(uc: &mut Engine, _call: &Call, args: Arguments) -> Result<Reply> {
    write_u32_if_set(uc, args[3], args.dword(2))?;
    return Reply::status(1);
}

/// Files through kernel32. A loader reads its payload from its own file this
/// way, often from behind the last section.
pub fn handler(symbol: &str) -> Option<Handler> {
    return match symbol {
        "createfilea" => entry(|uc, call, args| create_file(uc, call, args, false), 7),
        "createfilew" => entry(|uc, call, args| create_file(uc, call, args, true), 7),
        "readfile" => entry(read_file, 5),
        "writefile" => entry(write_file, 5),
        "writeconsolea" | "writeconsolew" => entry(write_console, 5),
        "getfilesize" => entry(get_file_size, 2),
        "getfilesizeex" => entry(get_file_size_ex, 2),
        "setfilepointer" => entry(set_file_pointer, 4),
        "setfilepointerex" => entry(set_file_pointer_ex, 5),
        "flushfilebuffers" => entry(|_, _, _| Reply::status(1), 1),
        "setendoffile" => entry(set_end_of_file, 1),
        "createfilemappinga" | "createfilemappingw" => entry(create_file_mapping, 6),
        "mapviewoffile" => entry(map_view_of_file, 5),
        "unmapviewoffile" => entry(unmap_view_of_file, 1),
        "getfileattributesa" => entry(|uc, _, args| get_file_attributes(uc, args, false), 1),
        "getfileattributesw" => entry(|uc, _, args| get_file_attributes(uc, args, true), 1),
        _ => None,
    };
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use super::*;
    use crate::arch::{Arch, BIT32, BIT64};
    use crate::guest::{read_u64, utf16_bytes};
    use crate::testing::{call, engine, place};

    const PLATFORMS: [&Arch; 2] = [&BIT64, &BIT32];
    const OPEN_EXISTING: u64 = 3;

    fn process(arch: &'static Arch) -> Engine {
        let mut uc = engine(arch);
        let content = Rc::new(b"head|payload".to_vec());
        uc.data_mut().process.files.add_file("Loader.exe", content);
        return uc;
    }

    fn open(uc: &mut Engine, path: &str, disposition: u64) -> u64 {
        let mut name = utf16_bytes(path);
        name.extend([0, 0]);
        let name = place(uc, &name);
        let arguments = [name, 0x8000_0000, 1, 0, disposition, 0x80, 0];
        return call(uc, "createfilew", &arguments).unwrap();
    }

    #[test]
    fn a_loader_reads_the_end_of_its_file() {
        for arch in PLATFORMS {
            let mut uc = process(arch);
            let handle = open(&mut uc, "C:\\files\\loader.exe", OPEN_EXISTING);
            assert_eq!(call(&mut uc, "getfilesize", &[handle, 0]), Some(12));
            let distance = (-7i32) as u32;
            let seek = [handle, distance.into(), 0, FILE_END];
            assert_eq!(call(&mut uc, "setfilepointer", &seek), Some(5));
            let (buffer, count) = (place(&mut uc, &[0xCC; 16]), place(&mut uc, &[0; 4]));
            assert_eq!(
                call(&mut uc, "readfile", &[handle, buffer, 16, count, 0]),
                Some(1)
            );
            assert_eq!(uc.mem_read_as_vec(buffer, 8).unwrap(), b"payload\xCC");
            assert_eq!(read_u32(&uc, count).unwrap(), 7);
            assert_eq!(
                call(&mut uc, "readfile", &[handle, buffer, 16, count, 0]),
                Some(1)
            );
            assert_eq!(read_u32(&uc, count).unwrap(), 0);
        }
    }

    #[test]
    fn a_loader_with_an_accent_in_its_name_opens_itself() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            let process = &mut uc.data_mut().process;
            process.files.add_file("Café.exe", Rc::new(vec![0; 8]));
            let path = "C:\\files\\Café.exe".to_string();
            process.module_paths.insert(0, path);
            let name = place(&mut uc, &[0; 64]);
            let length = call(&mut uc, "getmodulefilenamea", &[0, name, 64]);
            assert_eq!(length, Some(17));
            assert_eq!(call(&mut uc, "getfileattributesa", &[name]), Some(0x20));
            let arguments = [name, 0x8000_0000, 1, 0, OPEN_EXISTING, 0x80, 0];
            let handle = call(&mut uc, "createfilea", &arguments).unwrap();
            assert_eq!(call(&mut uc, "getfilesize", &[handle, 0]), Some(8));
        }
    }

    #[test]
    fn a_long_distance_is_passed_as_the_platform_does() {
        let mut uc = process(&BIT64);
        let output = place(&mut uc, &[0; 8]);
        let handle = open(&mut uc, "loader.exe", OPEN_EXISTING);
        // the fifth argument is only there in 32-bit code
        let seek = [handle, (-4i64) as u64, output, FILE_END, 0];
        assert_eq!(call(&mut uc, "setfilepointerex", &seek), Some(1));
        assert_eq!(read_u64(&uc, output).unwrap(), 8);
        let mut uc = process(&BIT32);
        let output = place(&mut uc, &[0; 8]);
        let handle = open(&mut uc, "loader.exe", OPEN_EXISTING);
        let seek = [handle, 0xFFFF_FFFC, 0xFFFF_FFFF, output, FILE_END];
        assert_eq!(call(&mut uc, "setfilepointerex", &seek), Some(1));
        assert_eq!(read_u64(&uc, output).unwrap(), 8);
        let seek = [handle, 0xFFFF_FFF0, 0xFFFF_FFFF, output, FILE_CURRENT];
        assert_eq!(call(&mut uc, "setfilepointerex", &seek), Some(0));
        assert_eq!(uc.data().process.last_error, ERROR_NEGATIVE_SEEK);
    }

    #[test]
    fn a_missing_file_is_reported() {
        for arch in PLATFORMS {
            let mut uc = process(arch);
            assert_eq!(open(&mut uc, "C:\\other.dat", OPEN_EXISTING), arch.mask);
            assert_eq!(uc.data().process.last_error, ERROR_FILE_NOT_FOUND);
            assert_eq!(open(&mut uc, "loader.exe", CREATE_NEW), arch.mask);
            assert_eq!(uc.data().process.last_error, ERROR_FILE_EXISTS);
        }
    }

    #[test]
    fn a_created_file_keeps_what_is_written() {
        for arch in PLATFORMS {
            let mut uc = process(arch);
            let handle = open(&mut uc, "C:\\temp\\stage.bin", CREATE_ALWAYS);
            let data = place(&mut uc, b"second stage");
            for _ in 0..2 {
                assert_eq!(
                    call(&mut uc, "writefile", &[handle, data, 12, 0, 0]),
                    Some(1)
                );
            }
            assert_eq!(call(&mut uc, "getfilesize", &[handle, 0]), Some(24));
            let again = open(&mut uc, "c:\\temp\\STAGE.BIN", OPEN_EXISTING);
            assert_ne!(again, handle);
            assert_eq!(call(&mut uc, "getfilesize", &[again, 0]), Some(24));
            let empty = open(&mut uc, "c:\\temp\\stage.bin", CREATE_ALWAYS);
            assert_eq!(uc.data().process.last_error, ERROR_ALREADY_EXISTS);
            assert_eq!(call(&mut uc, "getfilesize", &[empty, 0]), Some(0));
        }
    }

    #[test]
    fn a_file_ends_where_its_pointer_is_put() {
        for arch in PLATFORMS {
            let mut uc = process(arch);
            let handle = open(&mut uc, "stage.bin", CREATE_ALWAYS);
            let data = place(&mut uc, b"0123456789");
            call(&mut uc, "writefile", &[handle, data, 10, 0, 0]);
            for (size, expected) in [(4u64, b"0123".to_vec()), (8, b"0123\0\0\0\0".to_vec())] {
                call(&mut uc, "setfilepointer", &[handle, size, 0, 0]);
                assert_eq!(call(&mut uc, "setendoffile", &[handle]), Some(1));
                let again = open(&mut uc, "stage.bin", OPEN_EXISTING);
                assert_eq!(call(&mut uc, "getfilesize", &[again, 0]), Some(size));
                let buffer = place(&mut uc, &[0xCC; 16]);
                let read = [again, buffer, 16, 0, 0];
                assert_eq!(call(&mut uc, "readfile", &read), Some(1));
                let content = uc.mem_read_as_vec(buffer, size as usize).unwrap();
                assert_eq!(content, expected);
            }
            assert_eq!(call(&mut uc, "setendoffile", &[0x999]), Some(0));
            assert_eq!(uc.data().process.last_error, ERROR_INVALID_HANDLE);
        }
    }

    #[test]
    fn the_input_itself_is_never_changed() {
        let mut uc = process(&BIT64);
        let handle = open(&mut uc, "loader.exe", CREATE_ALWAYS);
        let data = place(&mut uc, b"changed");
        call(&mut uc, "writefile", &[handle, data, 7, 0, 0]);
        assert_eq!(call(&mut uc, "getfilesize", &[handle, 0]), Some(7));
        let input = open(&mut uc, "loader.exe", OPEN_EXISTING);
        assert_eq!(call(&mut uc, "getfilesize", &[input, 0]), Some(12));
    }

    #[test]
    fn a_file_can_be_mapped_from_an_offset() {
        for arch in PLATFORMS {
            let mut uc = process(arch);
            let handle = open(&mut uc, "loader.exe", OPEN_EXISTING);
            // An error that stays would mean that the name was in use.
            uc.data_mut().process.last_error = ERROR_ALREADY_EXISTS;
            let section = call(&mut uc, "createfilemappinga", &[handle, 0, 2, 0, 0, 0]).unwrap();
            assert_eq!(uc.data().process.last_error, 0);
            let view = call(&mut uc, "mapviewoffile", &[section, 4, 0, 0, 0]).unwrap();
            assert_eq!(uc.mem_read_as_vec(view, 12).unwrap(), b"head|payload");
            assert_eq!(call(&mut uc, "unmapviewoffile", &[view]), Some(1));
            assert!(uc.mem_read_as_vec(view, 1).is_err());
            assert_eq!(call(&mut uc, "unmapviewoffile", &[view]), Some(0));
            assert_eq!(
                call(&mut uc, "mapviewoffile", &[0x999, 4, 0, 0, 0]),
                Some(0)
            );
        }
    }
}
