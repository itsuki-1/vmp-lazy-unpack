use serde_json::{json, Value};
use x86rc_emu::{Access, Register};

use crate::api::{emulate_import, Call};
use crate::arch::Arch;
use crate::error::Result;
use crate::report::{bytes_value, hex, to_object, EventKind, Object};
use crate::tracer::{
    add_event, bit32, bit64, fail, ip, merge, read_register, register_state, stop, stop_event,
    Engine, Platform,
};
use crate::windows::constants::STATUS_PRIVILEGED_INSTRUCTION;
use crate::x86::TRAP_FLAG;

/// SSE3, carryless multiply, SSSE3, SSE4.1, SSE4.2, AES, random numbers and
/// the hypervisor: what the emulated processor announces but cannot run, so
/// that programs take the path they have for processors without it.
const HIDDEN_FEATURES: u32 =
    1 | 1 << 1 | 1 << 9 | 1 << 19 | 1 << 20 | 1 << 25 | 1 << 30 | 1 << 31;
/// The bit manipulation instruction sets of leaf 7.
const HIDDEN_EXTENDED_FEATURES: u32 = 1 << 3 | 1 << 8;
/// How far the time stamp counter moves between two reads.
const TIMESTAMP_DELTA: u64 = 43_000_000;

fn handle_cpuid(uc: &Engine, leaf: u32, subleaf: u32) -> Option<[u32; 4]> {
    let [eax, ebx, ecx, edx] = uc.cpuid(leaf, subleaf);
    return match leaf {
        1 => Some([eax, ebx, ecx & !HIDDEN_FEATURES, edx]),
        7 => Some([eax, ebx & !HIDDEN_EXTENDED_FEATURES, ecx, edx]),
        0x4000_0000..0x5000_0000 => Some([0; 4]),
        _ => None,
    };
}

pub fn guest_cpuid(uc: &Engine, leaf: u32, subleaf: u32) -> [u32; 4] {
    handle_cpuid(uc, leaf, subleaf).unwrap_or_else(|| uc.cpuid(leaf, subleaf))
}

pub fn on_cpuid(uc: &mut Engine) -> bool {
    let leaf = read_register(uc, Register::Eax);
    let subleaf = read_register(uc, Register::Ecx);
    let values = handle_cpuid(uc, leaf as u32, subleaf as u32).map(|values| values.map(u64::from));
    let mut event = to_object(
        json!({ "leaf": hex(leaf), "subleaf": hex(subleaf), "action": if values.is_some() { "emulated" } else { "native" } }),
    );
    if let Some(values) = values {
        // Written in full, as 64-bit code in a 32-bit process expects.
        let registers = [Register::Rax, Register::Rbx, Register::Rcx, Register::Rdx];
        let mut output = Object::new();
        for ((name, register), value) in ["eax", "ebx", "ecx", "edx"]
            .into_iter()
            .zip(registers)
            .zip(values)
        {
            let written = uc.reg_write(register, value);
            fail(uc, written);
            output.insert(name.to_string(), hex(value));
        }
        event.insert("output".to_string(), output.into());
    }
    let address = ip(uc);
    add_event(uc, EventKind::Cpuid, address, event);
    return values.is_some();
}

/// Reads the time stamp counter, which also moves while the program sleeps.
/// `rdtscp` returns the number of the processor in addition.
pub fn on_timestamp(uc: &mut Engine, with_processor: bool) {
    let trace = &mut uc.data_mut().trace;
    trace.timestamp = trace.timestamp.saturating_add(TIMESTAMP_DELTA);
    let value = trace.timestamp;
    let written = uc
        .reg_write(Register::Rax, value & 0xFFFF_FFFF)
        .and_then(|_| uc.reg_write(Register::Rdx, value >> 32))
        .and_then(|_| {
            if with_processor {
                return uc.reg_write(Register::Rcx, 0);
            }
            return Ok(());
        });
    fail(uc, written);
}

pub fn on_invalid_memory(
    uc: &mut Engine,
    access: Access,
    address: u64,
    size: usize,
    value: i64,
) -> bool {
    let at = ip(uc);
    stop(
        uc,
        EventKind::InvalidMemory,
        at,
        to_object(
            json!({ "access": access as i32, "memory_address": address, "size": size, "value": value }),
        ),
    );
    return false;
}

pub fn on_peb_read(uc: &mut Engine, address: u64, size: usize) {
    let at = ip(uc);
    let value = uc
        .mem_read_as_vec(address, size)
        .map_or(Value::from("unavailable"), |bytes| bytes_value(&bytes));
    let details = to_object(
        json!({ "memory_address": address, "peb_offset": address.wrapping_sub(uc.data().arch.peb_base), "size": size, "value": value }),
    );
    add_event(uc, EventKind::PebMemoryRead, at, details);
}

pub fn single_step_trap(uc: &mut Engine, number: u32, active: bool) -> Option<(u64, u64)> {
    let address = ip(uc);
    let flags = read_register(uc, Register::Eflags);
    if number == 1 && flags & TRAP_FLAG != 0 && !active {
        return Some((address, flags));
    }
    stop(
        uc,
        EventKind::UnhandledInterrupt,
        address,
        to_object(json!({ "interrupt": number })),
    );
    return None;
}

/// Programs may not execute `hlt`, and the emulator stops behind it.
pub fn on_halt(uc: &mut Engine) {
    let address = ip(uc).wrapping_sub(1);
    let raise = match uc.data().platform {
        Platform::Bit32(_) => bit32::trap_flag::raise,
        Platform::Bit64(_) => bit64::trap_flag::raise,
    };
    raise(uc, STATUS_PRIVILEGED_INSTRUCTION, address);
}

pub fn clear_trap_flag(uc: &mut Engine) -> Result<()> {
    let flags = uc.reg_read(Register::Eflags)?;
    uc.reg_write(Register::Eflags, flags & !TRAP_FLAG)?;
    return Ok(());
}

pub fn dispatch_event(uc: &mut Engine, ip: u64, code: u64, handler: u64, frame: u64) {
    add_event(
        uc,
        EventKind::SingleStepDispatch,
        ip,
        to_object(
            json!({ "exception_code": hex(code), "handler": handler, "establisher_frame": frame }),
        ),
    );
}

pub fn return_event(uc: &mut Engine, ip: u64, changes: Object, flags: u64) {
    add_event(
        uc,
        EventKind::SingleStepReturn,
        ip,
        to_object(json!({ "changes": changes, "eflags": flags })),
    );
}

pub fn unsupported_event(uc: &mut Engine, ip: u64, message: String) {
    stop(
        uc,
        EventKind::SingleStepUnsupported,
        ip,
        to_object(json!({ "error": message })),
    );
}

pub fn handle_syscall(
    uc: &mut Engine,
    call_arch: &'static Arch,
    register: Option<Register>,
    address: Option<u64>,
    argument_base: Option<u64>,
    convention: Option<&str>,
) -> Option<u64> {
    let address = address.unwrap_or_else(|| read_register(uc, call_arch.ip));
    // Windows takes the number from eax, also in 64-bit code.
    let number = read_register(uc, call_arch.ax) & 0xFFFF_FFFF;
    let mut extra = Object::new();
    if let Some(convention) = convention {
        extra = to_object(json!({ "convention": convention, "argument_base": argument_base }));
    }
    let syscall = uc.data().imports.syscall_catalog.get(&number).cloned();
    let names: &[String] = syscall.as_ref().map_or(&[], |syscall| &syscall.names);
    let flags = read_register(uc, Register::Eflags);
    let mut result = None;
    if let Some(syscall) = syscall.as_ref().filter(|syscall| !syscall.names.is_empty()) {
        match emulate_import(
            uc,
            syscall.handler,
            register,
            Call {
                arch: call_arch,
                argument_base,
            },
        ) {
            Ok(reply) => {
                result = reply.result.value();
                extra.extend(reply.details);
            }
            Err(failure) => {
                extra.insert("error".to_string(), failure.0.into());
            }
        }
    }
    if convention.is_some() && result.is_none_or(|value| value & 0x8000_0000 != 0) {
        let frame = argument_base.unwrap_or_else(|| read_register(uc, call_arch.sp));
        let bytes = uc
            .mem_read_as_vec(frame, 64)
            .map_or(Value::Null, |bytes| bytes_value(&bytes));
        extra.extend(to_object(
            json!({ "registers": register_state(uc, call_arch), "argument_bytes": bytes }),
        ));
    }
    let base = to_object(
        json!({ "syscall_number": number, "syscall_names": names, "action": result.map_or("unsupported", |_| "model"), "result": result }),
    );
    add_event(uc, EventKind::Syscall, address, merge(base, extra));
    let Some(result) = result else {
        stop_event(uc);
        return None;
    };
    let mut written = uc.reg_write(call_arch.ax, result);
    if call_arch.bits == 64 {
        written = written
            .and_then(|_| uc.reg_write(Register::Rcx, address + 2))
            .and_then(|_| uc.reg_write(Register::R11, flags));
    }
    fail(uc, written);
    return Some(result);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arch::{BIT32, BIT64};
    use crate::guest::read_u64;
    use crate::tracer::testing::{
        add_syscall, in_long_mode, process, run, DATA, LEAVE, MODES, OUTSIDE,
    };
    use crate::windows::constants::STATUS_INVALID_HANDLE;

    #[test]
    fn the_time_stamp_is_the_same_clock_in_both_modes() {
        #[rustfmt::skip]
        let measure = [
            0x0F, 0x31, // rdtsc
            0x89, 0xD7, // mov edi, edx
            0x89, 0xC6, // mov esi, eax
            0x0F, 0x01, 0xF9, // rdtscp
            0x29, 0xF0, // sub eax, esi
        ];
        for arch in [&BIT64, &BIT32] {
            for mode in MODES {
                let mut uc = process(arch, &[&measure[..], &LEAVE].concat());
                // Sleeping moves the counter, so what it says here counts.
                uc.data_mut().trace.timestamp = 7 << 32;
                assert_eq!(run(&mut uc, mode), (EventKind::ModuleExit, OUTSIDE));
                assert_eq!(read_register(&uc, arch.di), 7);
                assert_eq!(read_register(&uc, arch.ax), TIMESTAMP_DELTA);
            }
        }
    }

    #[test]
    fn results_clear_the_upper_halves_in_64_bit_code() {
        #[rustfmt::skip]
        let code = [
            0x48, 0x83, 0xC8, 0xFF, // or rax, -1
            0x48, 0x83, 0xC9, 0xFF, // or rcx, -1
            0x48, 0x83, 0xCA, 0xFF, // or rdx, -1
            0x0F, 0x01, 0xF9, // rdtscp
            0x48, 0x09, 0xC2, // or rdx, rax
            0x48, 0x09, 0xCA, // or rdx, rcx
            0x48, 0xC1, 0xEA, 0x20, // shr rdx, 20h
            0x89, 0x14, 0x25, 0x00, 0x10, 0x40, 0x00, // mov [DATA], edx
            0xB8, 0x01, 0x00, 0x00, 0x00, // mov eax, 1
            0x48, 0x83, 0xC9, 0xFF, // or rcx, -1
            0x48, 0x83, 0xCA, 0xFF, // or rdx, -1
            0x48, 0x83, 0xCB, 0xFF, // or rbx, -1
            0x0F, 0xA2, // cpuid
            0x48, 0x09, 0xD8, // or rax, rbx
            0x48, 0x09, 0xC8, // or rax, rcx
            0x48, 0x09, 0xD0, // or rax, rdx
            0x48, 0xC1, 0xE8, 0x20, // shr rax, 20h
            0x89, 0x04, 0x25, 0x04, 0x10, 0x40, 0x00, // mov [DATA+4], eax
        ];
        let programs = [(&BIT64, code.to_vec()), (&BIT32, in_long_mode(&code))];
        for (arch, program) in programs {
            for mode in MODES {
                let mut uc = process(arch, &[&program[..], &LEAVE].concat());
                uc.mem_write(DATA, &[0xCC; 8]).unwrap();
                assert_eq!(run(&mut uc, mode), (EventKind::ModuleExit, OUTSIDE));
                assert_eq!(read_u64(&uc, DATA).unwrap(), 0);
            }
        }
    }

    #[test]
    fn the_system_call_number_is_the_low_half_of_rax() {
        #[rustfmt::skip]
        let close = [
            0x49, 0xC7, 0xC2, 0x34, 0x12, 0x00, 0x00, // mov r10, 1234h
            0x48, 0xB8, 0x0F, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, // mov rax, 10000000Fh
            0x0F, 0x05, // syscall
        ];
        for mode in MODES {
            let mut uc = process(&BIT64, &[&close[..], &LEAVE].concat());
            add_syscall(&mut uc, 0xF, "NtClose");
            assert_eq!(run(&mut uc, mode), (EventKind::ModuleExit, OUTSIDE));
            let status = read_register(&uc, Register::Rax);
            assert_eq!(status, STATUS_INVALID_HANDLE);
        }
    }
}
