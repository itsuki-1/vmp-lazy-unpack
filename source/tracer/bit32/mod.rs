pub mod trap_flag;

use x86rc_emu::Register;

use crate::arch::{BIT32, BIT64};
use crate::guest;
use crate::report::{EventKind, Object};
use crate::tracer::traps::handle_syscall;
use crate::tracer::{fail, read_register, stop, Engine, Platform, Tracer};
use crate::windows::bit32::wow64::{FAST_CALL, FAST_RETURN, WOW64_CALL};
use crate::windows::constants::{STATUS_ACCESS_VIOLATION, STATUS_ILLEGAL_INSTRUCTION};
use crate::windows::memory::VirtualMemory;
use crate::x86::WOW64_CODE_SELECTOR;

#[derive(Default)]
pub struct State {
    pub wow64: bool,
    pub virtual_memory: VirtualMemory,
    pub trap_flag: trap_flag::TrapFlag,
}

pub fn state(tracer: &mut Tracer) -> &mut State {
    let Platform::Bit32(state) = &mut tracer.platform else {
        unreachable!("32-bit state on a 64-bit process");
    };
    return state;
}

pub fn special_block(uc: &mut Engine, address: u64) -> bool {
    let known = &uc.data().process.known;
    let (fast_call, fast_return, wow64) =
        (known.fast_call, known.fast_return, known.wow64_transition);
    let gate = [FAST_CALL, FAST_RETURN, WOW64_CALL].contains(&address)
        || [fast_call, fast_return, wow64].contains(&Some(address));
    if gate {
        if address == WOW64_CALL || Some(address) == wow64 {
            let sp = read_register(uc, Register::Esp);
            if handle_syscall(uc, &BIT32, None, None, Some(sp + 8), Some("wow64")).is_some() {
                let return_address = guest::read_u32(uc, sp).unwrap_or(0);
                let moved = uc
                    .reg_write(Register::Eip, return_address)
                    .and_then(|_| uc.reg_write(Register::Esp, sp + 4));
                fail(uc, moved);
            }
        } else {
            let target = [(fast_call, FAST_CALL), (fast_return, FAST_RETURN)]
                .into_iter()
                .find_map(|(known, target)| (known == Some(address)).then_some(target));
            if let Some(target) = target {
                let written = uc.reg_write(Register::Eip, target);
                fail(uc, written);
            }
        }
        return true;
    }
    if state(uc.data_mut()).trap_flag.active
        && uc.data().process.known.rtl_unwind.contains(&address)
    {
        trap_flag::unwind(uc);
        return true;
    }
    return false;
}

pub fn on_sysenter(uc: &mut Engine) {
    let frame = read_register(uc, Register::Edx);
    if handle_syscall(uc, &BIT32, None, None, Some(frame + 8), Some("sysenter")).is_none() {
        return;
    }
    let written = uc
        .reg_write(Register::Esp, frame)
        .and_then(|_| uc.reg_write(Register::Ecx, frame))
        .and_then(|_| uc.reg_write(Register::Edx, FAST_RETURN))
        .and_then(|_| uc.reg_write(Register::Eip, FAST_RETURN));
    fail(uc, written);
}

pub fn on_interrupt(uc: &mut Engine, number: u32) {
    if number != 0x2E {
        trap_flag::interrupt(uc, number);
        return;
    }
    // The interrupt is reported behind the instruction.
    let address = read_register(uc, Register::Eip).wrapping_sub(2);
    let convention = Some("int2e");
    if !state(uc.data_mut()).wow64 {
        let base = read_register(uc, Register::Edx);
        handle_syscall(uc, &BIT32, None, Some(address), Some(base), convention);
    } else if runs_64_bit_code(uc) {
        let register = Some(Register::R10);
        handle_syscall(uc, &BIT64, register, Some(address), None, convention);
    } else {
        // The processor refuses the interrupt here, unlike `syscall`.
        trap_flag::raise(uc, STATUS_ACCESS_VIOLATION, address);
    }
}

/// Whether a process that runs under WoW64 has switched to 64-bit code.
fn runs_64_bit_code(uc: &Engine) -> bool {
    return read_register(uc, Register::Cs) == WOW64_CODE_SELECTOR;
}

pub fn on_syscall(uc: &mut Engine) {
    let wow64 = state(uc.data_mut()).wow64;
    if wow64 && runs_64_bit_code(uc) {
        handle_syscall(uc, &BIT64, Some(Register::R10), None, None, Some("32bit"));
        return;
    }
    let address = read_register(uc, Register::Eip);
    if wow64 {
        // 32-bit code has to go through the gate.
        trap_flag::raise(uc, STATUS_ILLEGAL_INSTRUCTION, address);
        return;
    }
    stop(
        uc,
        EventKind::UnsupportedSyscallMode,
        address,
        Object::new(),
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::guest::read_u64;
    use crate::tracer::testing::{
        add_syscall, in_long_mode, process, run, DATA, LEAVE, MODES, OUTSIDE,
    };
    use crate::windows::constants::STATUS_INVALID_HANDLE;

    #[test]
    fn int_2e_in_64_bit_code_is_a_system_call_like_syscall() {
        #[rustfmt::skip]
        let close = [
            0x49, 0xC7, 0xC2, 0x34, 0x12, 0x00, 0x00, // mov r10, 1234h
            0xB8, 0x0F, 0x00, 0x00, 0x00, // mov eax, 0Fh
            0xCD, 0x2E, // int 2Eh
        ];
        for mode in MODES {
            let program = [&in_long_mode(&close)[..], &LEAVE].concat();
            let mut uc = process(&BIT32, &program);
            add_syscall(&mut uc, 0xF, "NtClose");
            assert_eq!(run(&mut uc, mode), (EventKind::ModuleExit, OUTSIDE));
            let status = read_register(&uc, Register::Eax);
            assert_eq!(status, STATUS_INVALID_HANDLE);
            let details = &uc.data().trace.events[0].details;
            assert_eq!(details["handle"], 0x1234);
        }
    }

    #[test]
    fn memory_allocated_through_the_64_bit_gate_is_below_4_gb() {
        #[rustfmt::skip]
        let allocate = [
            0x48, 0x83, 0xEC, 0x40, // sub rsp, 40h
            0x49, 0xC7, 0xC2, 0xFF, 0xFF, 0xFF, 0xFF, // mov r10, -1
            0xBA, 0x00, 0x10, 0x40, 0x00, // mov edx, DATA
            0x45, 0x31, 0xC0, // xor r8d, r8d
            0x41, 0xB9, 0x08, 0x10, 0x40, 0x00, // mov r9d, DATA + 8
            0x48, 0xC7, 0x44, 0x24, 0x28, 0x00, 0x30, 0x00, 0x00, // mov qword [rsp+28h], 3000h
            0x48, 0xC7, 0x44, 0x24, 0x30, 0x04, 0x00, 0x00, 0x00, // mov qword [rsp+30h], 4
            0xB8, 0x18, 0x00, 0x00, 0x00, // mov eax, 18h
            0x0F, 0x05, // syscall
            0x48, 0x83, 0xC4, 0x40, // add rsp, 40h
        ];
        let program = [&in_long_mode(&allocate)[..], &LEAVE].concat();
        for mode in MODES {
            let mut uc = process(&BIT32, &program);
            add_syscall(&mut uc, 0x18, "NtAllocateVirtualMemory");
            guest::write_u32(&mut uc, DATA + 8, 0x5000).unwrap();
            assert_eq!(run(&mut uc, mode), (EventKind::ModuleExit, OUTSIDE));
            assert_eq!(read_register(&uc, Register::Eax), 0);
            let address = read_u64(&uc, DATA).unwrap();
            assert!(address != 0 && address < BIT32.user_top, "0x{:x}", address);
        }
    }
}
