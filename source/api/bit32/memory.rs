use serde_json::json;

use crate::api::common::{self, set_error};
use crate::api::{writable_range, write_region, Arguments, Call, Reply};
use crate::error::Result;
use crate::guest::{read_ptr, write_u32_if_set};
use crate::report::{to_object, Object};
use crate::tracer::{is_mapped, Engine};
use crate::windows::constants::{
    ERROR_INVALID_ADDRESS, ERROR_INVALID_PARAMETER, ERROR_NOACCESS, ERROR_NOT_ENOUGH_MEMORY,
    MEM_RELEASE, MEM_RESERVE, STATUS_ACCESS_VIOLATION, STATUS_CONFLICTING_ADDRESSES,
    STATUS_FREE_VM_NOT_AT_BASE, STATUS_INVALID_HANDLE, STATUS_MEMORY_NOT_ALLOCATED,
    STATUS_NOT_COMMITTED, STATUS_NO_MEMORY,
};
use crate::windows::memory::{MemoryError, VirtualMemory};
use crate::windows::{round_down, round_up, PAGE_SIZE};

/// Runs `operation` on the blocks and views of a process of either width. They
/// leave the engine for that long, because the operation changes both.
pub fn with_memory<T>(
    uc: &mut Engine,
    operation: impl FnOnce(&mut VirtualMemory, &mut Engine) -> T,
) -> T {
    let tracer = uc.data_mut();
    let room = if tracer.discovery.loader {
        tracer.arch.emu_heap_size
    } else {
        0
    };
    let mut memory = std::mem::take(tracer.memory_mut());
    memory.room = room;
    let result = operation(&mut memory, uc);
    *uc.data_mut().memory_mut() = memory;
    return result;
}

pub fn memory_arguments(
    uc: &Engine,
    call: &Call,
    process: u64,
    base: u64,
    size: u64,
) -> Result<(u64, u64), MemoryError> {
    if process != call.current_process() {
        return Err(MemoryError::Status(STATUS_INVALID_HANDLE));
    }
    if !writable_range(uc, base, call.arch.ptr) || !writable_range(uc, size, call.arch.ptr) {
        return Err(MemoryError::Status(STATUS_ACCESS_VIOLATION));
    }
    return Ok((
        read_ptr(uc, call.arch, base)?,
        read_ptr(uc, call.arch, size)?,
    ));
}

/// Reserves and commits memory. Committing pages of the traced image again
/// would change their protection, which belongs to the tracer.
fn allocate_pages(
    uc: &mut Engine,
    [address, size, zero_bits]: [u64; 3],
    flags: u32,
    protection: u32,
) -> Result<(u64, u64), MemoryError> {
    let tracer = uc.data();
    let commits = address != 0 && flags & MEM_RESERVE == 0;
    if commits && tracer.in_module(address) && tracer.allocation_at(address).is_some() {
        let start = round_down(address, PAGE_SIZE);
        let end = round_up(address.saturating_add(size), PAGE_SIZE);
        return Ok((start, end - start));
    }
    // A 32-bit process that calls through the 64-bit gate still needs an address
    // it can use, so the process counts here and not the caller.
    let arch = tracer.arch;
    return with_memory(uc, |memory, uc| {
        memory.allocate(uc, arch, address, size, zero_bits, flags, protection)
    });
}

fn allocate(
    uc: &mut Engine,
    call: &Call,
    args: Arguments,
    details: &mut Object,
) -> Result<(u64, u64), MemoryError> {
    let [process, base, zero_bits, size] = *args;
    let (address, length) = memory_arguments(uc, call, process, base, size)?;
    let flags = call.stack_dword(uc, 4)? as u32;
    let protection = call.stack_dword(uc, 5)? as u32;
    *details = to_object(
        json!({ "requested_base": address, "region_size": length, "allocation_type": flags, "protection": protection }),
    );
    let region = allocate_pages(uc, [address, length, zero_bits], flags, protection)?;
    write_region(uc, call, (base, size), region)?;
    return Ok(region);
}

pub fn nt_allocate_virtual_memory(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let mut details = Object::new();
    return match allocate(uc, call, args, &mut details) {
        Ok((address, length)) => {
            details.insert("base_address".to_string(), address.into());
            details.insert("region_size".to_string(), length.into());
            Reply::value(0, details)
        }
        Err(failure) => Reply::value(failure.status(), details),
    };
}

fn free(uc: &mut Engine, call: &Call, args: Arguments) -> Result<(), MemoryError> {
    let [process, base, size, flags] = *args;
    let (address, length) = memory_arguments(uc, call, process, base, size)?;
    let region = with_memory(uc, |memory, uc| {
        memory.free(uc, address, length, flags as u32)
    })?;
    write_region(uc, call, (base, size), region)?;
    return Ok(());
}

pub fn nt_free_virtual_memory(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    return Reply::status(free(uc, call, args).err().map_or(0, MemoryError::status));
}

/// Protecting memory the manager does not know changes nothing, but it fails
/// like in Windows when there is none.
fn ensure_mapped(uc: &Engine, address: u64) -> Result<(), MemoryError> {
    if is_mapped(uc, address) {
        return Ok(());
    }
    return Err(MemoryError::Status(STATUS_CONFLICTING_ADDRESSES));
}

fn protect(uc: &mut Engine, call: &Call, args: Arguments) -> Result<bool, MemoryError> {
    let [process, base, size, protection] = *args;
    let (address, length) = memory_arguments(uc, call, process, base, size)?;
    if !common::protection_applies(uc, address) {
        ensure_mapped(uc, address)?;
        return Ok(false);
    }
    let old_pointer = call.stack_slot(uc, 4)?;
    if !writable_range(uc, old_pointer, 4) {
        return Err(MemoryError::Status(STATUS_ACCESS_VIOLATION));
    }
    let (start, length, old) = with_memory(uc, |memory, uc| {
        memory.protect(uc, address, length, protection as u32)
    })?;
    write_u32_if_set(uc, old_pointer, old.into())?;
    write_region(uc, call, (base, size), (start, length))?;
    return Ok(true);
}

pub fn nt_protect_virtual_memory(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    return match protect(uc, call, args) {
        Ok(true) => Reply::status(0),
        Ok(false) => {
            let written = call
                .stack_slot(uc, 4)
                .and_then(|old| write_u32_if_set(uc, old, 0x20));
            Reply::status(if written.is_ok() {
                0
            } else {
                STATUS_ACCESS_VIOLATION
            })
        }
        Err(failure) => Reply::status(failure.status()),
    };
}

pub fn memory_error(uc: &mut Engine, failure: MemoryError) -> Result<Reply> {
    let code = match failure.status() {
        STATUS_NO_MEMORY => ERROR_NOT_ENOUGH_MEMORY,
        STATUS_CONFLICTING_ADDRESSES
        | STATUS_FREE_VM_NOT_AT_BASE
        | STATUS_MEMORY_NOT_ALLOCATED
        | STATUS_NOT_COMMITTED => ERROR_INVALID_ADDRESS,
        STATUS_ACCESS_VIOLATION => ERROR_NOACCESS,
        _ => ERROR_INVALID_PARAMETER,
    };
    return set_error(uc, code, 0);
}

/// What a call of `VirtualAlloc` asks for.
pub fn request_details(args: Arguments) -> Object {
    return to_object(json!({
        "requested_base": args[0],
        "allocation_size": args[1],
        "allocation_type": args.dword(2),
        "protection": args.dword(3),
    }));
}

pub fn virtual_alloc(uc: &mut Engine, _call: &Call, args: Arguments) -> Result<Reply> {
    let [address, size, ..] = *args;
    let (flags, protection) = (args.dword(2) as u32, args.dword(3) as u32);
    let mut details = request_details(args);
    return match allocate_pages(uc, [address, size, 0], flags, protection) {
        Ok((base, length)) => {
            details.insert("base_address".to_string(), base.into());
            details.insert("region_size".to_string(), length.into());
            Reply::value(base, details)
        }
        Err(failure) => {
            let mut reply = memory_error(uc, failure)?;
            reply.details = details;
            Ok(reply)
        }
    };
}

pub fn virtual_free(uc: &mut Engine, _call: &Call, args: Arguments) -> Result<Reply> {
    let [address, size, flags, _] = *args;
    let flags = flags as u32;
    // The native call releases parts of a block, this one only whole ones.
    if flags & MEM_RELEASE != 0 && size != 0 {
        return set_error(uc, ERROR_INVALID_PARAMETER, 0);
    }
    return match with_memory(uc, |memory, uc| memory.free(uc, address, size, flags)) {
        Ok(_) => Reply::status(1),
        Err(failure) => memory_error(uc, failure),
    };
}

pub fn virtual_protect(uc: &mut Engine, _call: &Call, args: Arguments) -> Result<Reply> {
    let [address, size, protection, old_pointer] = *args;
    if !common::protection_applies(uc, address) {
        if let Err(failure) = ensure_mapped(uc, address) {
            return memory_error(uc, failure);
        }
        write_u32_if_set(uc, old_pointer, 0x40)?;
        return Reply::status(1);
    }
    if !writable_range(uc, old_pointer, 4) {
        return memory_error(uc, MemoryError::Status(STATUS_ACCESS_VIOLATION));
    }
    return match with_memory(uc, |memory, uc| {
        memory.protect(uc, address, size, protection as u32)
    }) {
        Ok((_, _, old)) => {
            write_u32_if_set(uc, old_pointer, old.into())?;
            Reply::status(1)
        }
        Err(failure) => memory_error(uc, failure),
    };
}

#[cfg(test)]
mod tests {
    use crate::arch::BIT32;
    use crate::guest::read_u64;
    use crate::testing::place;
    use crate::tracer::testing::{call_native, process};

    #[test]
    fn a_64_bit_caller_gets_memory_the_process_can_address() {
        for flags in [0x3000, 0x10_3000] {
            let mut uc = process(&BIT32, &[]);
            let base = place(&mut uc, &[0; 8]);
            let size = place(&mut uc, &0x5000u64.to_le_bytes());
            let arguments = [u64::MAX, base, 0, size, flags, 4];
            let status = call_native(&mut uc, "ntallocatevirtualmemory", &arguments);
            assert_eq!(status, Some(0));
            let address = read_u64(&uc, base).unwrap();
            let end = address + read_u64(&uc, size).unwrap();
            assert!(address != 0 && end <= BIT32.user_top, "0x{:x}", address);
        }
    }
}
