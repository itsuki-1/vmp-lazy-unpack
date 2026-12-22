use std::collections::HashSet;

use serde_json::json;
use x86rc_emu::{Context, HookId, Permission, Register};

use crate::arch::BIT32;
use crate::binary;
use crate::error::{error, Result};
use crate::guest;
use crate::report::{to_object, EventKind, Object};
use crate::tracer::bit32::state;
use crate::tracer::traps::{
    clear_trap_flag, dispatch_event, return_event, single_step_trap, unsupported_event,
};
use crate::tracer::{
    add_event, map_step_area, read_register, restore_context, write_exception_record, Engine,
    Platform,
};
use crate::windows::constants::{STATUS_ACCESS_VIOLATION, STATUS_SINGLE_STEP, STATUS_UNWIND};
use crate::x86::{TRAP_FLAG, WOW64_CODE_SELECTOR};

const CONTEXT_REGISTERS: [(&str, Register, usize); 22] = [
    ("edi", Register::Edi, 0x9C),
    ("esi", Register::Esi, 0xA0),
    ("ebx", Register::Ebx, 0xA4),
    ("edx", Register::Edx, 0xA8),
    ("ecx", Register::Ecx, 0xAC),
    ("eax", Register::Eax, 0xB0),
    ("ebp", Register::Ebp, 0xB4),
    ("eip", Register::Eip, 0xB8),
    ("eflags", Register::Eflags, 0xC0),
    ("esp", Register::Esp, 0xC4),
    ("gs", Register::Gs, 0x8C),
    ("fs", Register::Fs, 0x90),
    ("es", Register::Es, 0x94),
    ("ds", Register::Ds, 0x98),
    ("cs", Register::Cs, 0xBC),
    ("ss", Register::Ss, 0xC8),
    ("dr0", Register::Dr0, 4),
    ("dr1", Register::Dr1, 8),
    ("dr2", Register::Dr2, 12),
    ("dr3", Register::Dr3, 16),
    ("dr6", Register::Dr6, 20),
    ("dr7", Register::Dr7, 24),
];
/// The bits of dr7 that turn on the four breakpoints.
const ENABLED_BREAKPOINTS: u64 = 0xFF;
const CONTEXT_SIZE: usize = 0x2CC;
const AREA_CONTEXT: u64 = BIT32.step_area + 0x1000;
const AREA_RECORD: u64 = BIT32.step_area + 0x2000;
const AREA_DISPATCHER: u64 = BIT32.step_area + 0x2100;
const AREA_RETURN: u64 = BIT32.step_area + 0x3000;
const UNWIND_CONTEXT: u64 = AREA_CONTEXT + 0x400;
const UNWIND_RECORD: u64 = AREA_RECORD + 0x100;
const UNWIND_RETURN: u64 = AREA_RETURN + 0x10;
const END_OF_CHAIN: u64 = 0xFFFF_FFFF;

#[derive(Default)]
struct Walk {
    saved: Option<Context>,
    frame: u64,
    next: u64,
    visited: HashSet<u64>,
}

impl Walk {
    fn next_handler(&self, uc: &Engine) -> Result<(u64, u64)> {
        let low = guest::read_u32(uc, BIT32.teb_base + 8)?;
        let high = guest::read_u32(uc, BIT32.teb_base + 4)?;
        let frame = self.frame;
        if self.visited.contains(&frame)
            || frame & 3 != 0
            || frame < low
            || frame > high.wrapping_sub(8)
        {
            return Err(error("invalid 32 bit exception chain"));
        }
        let next = guest::read_u32(uc, frame)?;
        let handler = guest::read_u32(uc, frame + 4)?;
        if !uc.data().in_module(handler) {
            return Err(error("32 bit exception handler outside image"));
        }
        return Ok((next, handler));
    }

    fn visit(&mut self, next: u64) {
        self.visited.insert(self.frame);
        self.next = next;
    }
}

#[derive(Default)]
struct Dispatch {
    walk: Walk,
    original: Vec<u8>,
    code: u64,
    ip: u64,
    sp: u64,
}

#[derive(Default)]
struct Unwind {
    walk: Walk,
    sp: u64,
    ip: u64,
    result: u64,
    target: u64,
    record: u64,
}

#[derive(Default)]
pub struct TrapFlag {
    pub active: bool,
    unwinding: bool,
    monitor: Option<HookId>,
    dispatch: Dispatch,
    unwind: Unwind,
}

fn flag<'a>(uc: &'a Engine) -> &'a TrapFlag {
    let Platform::Bit32(state) = &uc.data().platform else {
        unreachable!("32-bit trap flag on a 64-bit process");
    };
    return &state.trap_flag;
}

fn flag_mut<'a>(uc: &'a mut Engine) -> &'a mut TrapFlag {
    return &mut state(uc.data_mut()).trap_flag;
}

fn save_context(uc: &mut Engine, address: u64) -> Result<Vec<u8>> {
    let mut data = vec![0u8; CONTEXT_SIZE];
    binary::write_u32(&mut data, 0, 0x1_0017)?;
    let breakpoints = uc.reg_read(Register::Dr7)? & ENABLED_BREAKPOINTS != 0;
    for (_, register, offset) in CONTEXT_REGISTERS {
        let value = uc.reg_read(register)?;
        let shown = match register {
            // Windows clears the trap flag before it calls a handler, so one
            // that just continues is not stepped again.
            Register::Eflags => value & !TRAP_FLAG,
            // Without a breakpoint it shows zeroes, not what the processor
            // starts with.
            Register::Dr6 | Register::Dr7 if !breakpoints => 0,
            _ => value,
        };
        binary::write_u32(&mut data, offset, shown)?;
    }
    uc.mem_write(address, &data)?;
    return Ok(data);
}

pub fn interrupt(uc: &mut Engine, number: u32) {
    let active = flag(uc).active;
    let Some((ip, _)) = single_step_trap(uc, number, active) else {
        return;
    };
    if let Err(failure) = start(uc, STATUS_SINGLE_STEP, ip) {
        unsupported(uc, failure.0);
    }
}

/// Raises the exception `code` for the instruction at `ip`.
pub fn raise(uc: &mut Engine, code: u64, ip: u64) {
    if flag(uc).active {
        unsupported(uc, "nested 32 bit exception".to_string());
        return;
    }
    // The context has to show the instruction, which may have passed already.
    let raised = uc
        .reg_write(Register::Eip, ip)
        .map_err(Into::into)
        .and_then(|_| start(uc, code, ip));
    if let Err(failure) = raised {
        unsupported(uc, failure.0);
    }
}

fn start(uc: &mut Engine, code: u64, ip: u64) -> Result<()> {
    if uc.reg_read(Register::Cs)? == WOW64_CODE_SELECTOR {
        return Err(error("exception in 64 bit code of a 32 bit process"));
    }
    release_monitor(uc);
    map_step_area(uc, Permission::ALL)?;
    let sp = uc.reg_read(Register::Esp)?;
    let saved = uc.context_save();
    let original = save_context(uc, AREA_CONTEXT)?;
    write_exception_record(uc, AREA_RECORD, code, ip)?;
    if code == STATUS_ACCESS_VIOLATION {
        // Two parameters: a read, of an address the processor does not tell.
        for (offset, value) in [(16, 2), (20, 0), (24, 0xFFFF_FFFF)] {
            guest::write_u32(uc, AREA_RECORD + offset, value)?;
        }
    }
    guest::write_u32(uc, AREA_DISPATCHER, 0)?;
    let frame = guest::read_u32(uc, BIT32.teb_base)?;
    let monitor = uc.add_block_hook(1, 0, |uc: &mut Engine, address, _| {
        observe_handler(uc, address);
        Ok(())
    });
    let state = flag_mut(uc);
    state.dispatch = Dispatch {
        walk: Walk {
            saved: Some(saved),
            frame,
            ..Walk::default()
        },
        original,
        code,
        ip,
        sp,
    };
    state.unwinding = false;
    state.active = true;
    state.monitor = Some(monitor);
    return dispatch(uc);
}

fn invoke(
    uc: &mut Engine,
    handler: u64,
    frame: u64,
    record: u64,
    context: u64,
    return_address: u64,
    stack: u64,
) -> Result<()> {
    let mut arguments = Vec::with_capacity(20);
    for value in [return_address, record, frame, context, AREA_DISPATCHER] {
        arguments.extend_from_slice(&(value as u32).to_le_bytes());
    }
    uc.mem_write(stack, &arguments)?;
    uc.reg_write(Register::Esp, stack)?;
    uc.reg_write(Register::Eip, handler)?;
    clear_trap_flag(uc)?;
    return Ok(());
}

fn dispatch(uc: &mut Engine) -> Result<()> {
    let Dispatch { walk, code, .. } = &flag(uc).dispatch;
    let (frame, code) = (walk.frame, *code);
    if frame == END_OF_CHAIN {
        let message = format!("unhandled 32 bit exception 0x{:X}", code);
        return Err(error(message));
    }
    let (next, handler) = walk.next_handler(uc)?;
    flag_mut(uc).dispatch.walk.visit(next);
    let state = &mut flag_mut(uc).dispatch;
    let (ip, sp, saved) = (state.ip, state.sp, state.walk.saved.take());
    restore_context(uc, &saved);
    flag_mut(uc).dispatch.walk.saved = saved;
    invoke(
        uc,
        handler,
        frame,
        AREA_RECORD,
        AREA_CONTEXT,
        AREA_RETURN,
        sp.wrapping_sub(0x100),
    )?;
    dispatch_event(uc, ip, code, handler, frame);
    return Ok(());
}

pub fn close(uc: &mut Engine) {
    flag_mut(uc).active = false;
}

pub fn release_monitor(uc: &mut Engine) {
    let state = flag_mut(uc);
    let monitor = if state.active {
        None
    } else {
        state.monitor.take()
    };
    if let Some(monitor) = monitor {
        let _ = uc.remove_hook(monitor);
    }
}

fn unsupported(uc: &mut Engine, message: String) {
    close(uc);
    let ip = read_register(uc, Register::Eip);
    unsupported_event(uc, ip, message);
}

fn observe_handler(uc: &mut Engine, address: u64) {
    let state = flag(uc);
    if !state.active || state.unwinding {
        return;
    }
    let (original_sp, original_ip) = (state.dispatch.sp, state.dispatch.ip);
    let sp = read_register(uc, Register::Esp);
    if uc.data().in_module(address) && sp >= original_sp {
        close(uc);
        let frame = read_register(uc, Register::Ebp);
        add_event(
            uc,
            EventKind::SingleStepUnwind,
            original_ip,
            to_object(json!({ "target_ip": address, "target_frame": frame })),
        );
    }
}

pub fn on_block(uc: &mut Engine, address: u64) -> bool {
    release_monitor(uc);
    if !flag(uc).active {
        return false;
    }
    return match block(uc, address) {
        Ok(handled) => handled,
        Err(failure) => {
            unsupported(uc, failure.0);
            true
        }
    };
}

fn block(uc: &mut Engine, address: u64) -> Result<bool> {
    if address == UNWIND_RETURN && flag(uc).unwinding {
        let frame = match uc.reg_read(Register::Eax)? {
            3 => guest::read_u32(uc, AREA_DISPATCHER)?,
            1 => flag(uc).unwind.walk.next,
            _ => return Err(error("unsupported 32 bit unwind")),
        };
        flag_mut(uc).unwind.walk.frame = frame;
        guest::write_u32(uc, BIT32.teb_base, frame)?;
        advance_unwind(uc)?;
        return Ok(true);
    }
    if address == AREA_RETURN {
        match uc.reg_read(Register::Eax)? {
            0 => resume(uc)?,
            1 => {
                let walk = &mut flag_mut(uc).dispatch.walk;
                walk.frame = walk.next;
                dispatch(uc)?;
            }
            _ => return Err(error("unsupported 32 bit exception")),
        }
        return Ok(true);
    }
    observe_handler(uc, address);
    return Ok(flag(uc).active && uc.data().in_module(address));
}

fn resume(uc: &mut Engine) -> Result<()> {
    let data = uc.mem_read_as_vec(AREA_CONTEXT, CONTEXT_SIZE)?;
    let saved = flag_mut(uc).dispatch.walk.saved.take();
    restore_context(uc, &saved);
    let original = std::mem::take(&mut flag_mut(uc).dispatch.original);
    let mut changes = Object::new();
    for (name, register, offset) in CONTEXT_REGISTERS {
        let value = u64::from(binary::read_u32(&data, offset)?);
        if value != u64::from(binary::read_u32(&original, offset)?) {
            changes.insert(name.to_string(), value.into());
        }
        uc.reg_write(register, value)?;
    }
    close(uc);
    let original_ip = flag(uc).dispatch.ip;
    let flags = uc.reg_read(Register::Eflags)?;
    return_event(uc, original_ip, changes, flags);
    return Ok(());
}

pub fn unwind(uc: &mut Engine) {
    if let Err(failure) = begin_unwind(uc) {
        unsupported(uc, failure.0);
    }
}

fn begin_unwind(uc: &mut Engine) -> Result<()> {
    let sp = uc.reg_read(Register::Esp)?;
    let return_address = guest::read_u32(uc, sp)?;
    let target = guest::read_u32(uc, sp + 4)?;
    let mut record = guest::read_u32(uc, sp + 12)?;
    let result = guest::read_u32(uc, sp + 16)?;
    let saved = uc.context_save();
    let frame = guest::read_u32(uc, BIT32.teb_base)?;
    save_context(uc, UNWIND_CONTEXT)?;
    if record == 0 {
        record = UNWIND_RECORD;
        write_exception_record(uc, record, STATUS_UNWIND, return_address)?;
    }
    let flags = guest::read_u32(uc, record + 4)? | 2 | if target == 0 { 4 } else { 0 };
    guest::write_u32(uc, record + 4, flags)?;
    let state = flag_mut(uc);
    state.unwind = Unwind {
        walk: Walk {
            saved: Some(saved),
            frame,
            ..Walk::default()
        },
        sp: sp + 20,
        ip: return_address,
        result,
        target,
        record,
    };
    state.unwinding = true;
    return advance_unwind(uc);
}

fn advance_unwind(uc: &mut Engine) -> Result<()> {
    let unwind = &flag(uc).unwind;
    let (frame, record, sp) = (unwind.walk.frame, unwind.record, unwind.sp);
    if frame == unwind.target {
        let registers = [
            (Register::Esp, sp),
            (Register::Eip, unwind.ip),
            (Register::Eax, unwind.result),
        ];
        let saved = flag_mut(uc).unwind.walk.saved.take();
        restore_context(uc, &saved);
        for (register, value) in registers {
            uc.reg_write(register, value)?;
        }
        flag_mut(uc).unwinding = false;
        return Ok(());
    }
    if frame == END_OF_CHAIN {
        return Err(error("32 bit unwind target not in exception chain"));
    }
    let (next, handler) = unwind.walk.next_handler(uc)?;
    flag_mut(uc).unwind.walk.visit(next);
    return invoke(
        uc,
        handler,
        frame,
        record,
        UNWIND_CONTEXT,
        UNWIND_RETURN,
        sp.wrapping_sub(0x114),
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tracer::testing::{in_long_mode, process, run, DATA, IMAGE, LEAVE, MODES, OUTSIDE};
    use crate::windows::constants::{STATUS_ILLEGAL_INSTRUCTION, STATUS_PRIVILEGED_INSTRUCTION};

    const HANDLER: u64 = IMAGE + 0x800;
    /// Where the code given to `guarded` starts.
    const GUARDED: u64 = IMAGE + 0x13;
    #[rustfmt::skip]
    const STEP: [u8; 13] = [
        0x9C, // pushfd
        0x81, 0x0C, 0x24, 0x00, 0x01, 0x00, 0x00, // or dword [esp], 100h
        0x9D, // popfd
        0x90, 0x90, 0x90, 0x90,
    ];

    /// Installs `HANDLER`, runs `code` and removes the handler again.
    fn guarded(code: &[u8]) -> Vec<u8> {
        #[rustfmt::skip]
        let install = [
            0x68, 0x00, 0x08, 0x40, 0x00, // push HANDLER
            0x64, 0xFF, 0x35, 0x00, 0x00, 0x00, 0x00, // push dword fs:[0]
            0x64, 0x89, 0x25, 0x00, 0x00, 0x00, 0x00, // mov fs:[0], esp
        ];
        #[rustfmt::skip]
        let remove = [
            0x64, 0x8F, 0x05, 0x00, 0x00, 0x00, 0x00, // pop dword fs:[0]
            0x83, 0xC4, 0x04, // add esp, 4
        ];
        return [&install, code, &remove, &LEAVE].concat();
    }

    #[test]
    fn a_handler_that_continues_sees_one_single_step() {
        #[rustfmt::skip]
        let handler = [
            0xFF, 0x05, 0x00, 0x10, 0x40, 0x00, // inc dword [DATA]
            0x8B, 0x44, 0x24, 0x0C, // mov eax, [esp+0Ch]
            0x8B, 0x80, 0xC0, 0x00, 0x00, 0x00, // mov eax, [eax+0C0h]
            0xA3, 0x04, 0x10, 0x40, 0x00, // mov [DATA+4], eax
            0x31, 0xC0, // xor eax, eax
            0xC3, // ret
        ];
        for mode in MODES {
            let mut uc = process(&BIT32, &guarded(&STEP));
            uc.mem_write(HANDLER, &handler).unwrap();
            assert_eq!(run(&mut uc, mode), (EventKind::ModuleExit, OUTSIDE));
            assert_eq!(guest::read_u32(&uc, DATA).unwrap(), 1);
            let flags = guest::read_u32(&uc, DATA + 4).unwrap();
            assert_eq!(flags & TRAP_FLAG, 0);
        }
    }

    /// Stores the code and the address of the exception and the address in
    /// the context at `DATA`, and goes on two bytes later.
    #[rustfmt::skip]
    const SKIP: [u8; 44] = [
        0x8B, 0x44, 0x24, 0x04, // mov eax, [esp+4]
        0x8B, 0x08, // mov ecx, [eax]
        0x89, 0x0D, 0x00, 0x10, 0x40, 0x00, // mov [DATA], ecx
        0x8B, 0x48, 0x0C, // mov ecx, [eax+0Ch]
        0x89, 0x0D, 0x04, 0x10, 0x40, 0x00, // mov [DATA+4], ecx
        0x8B, 0x44, 0x24, 0x0C, // mov eax, [esp+0Ch]
        0x8B, 0x88, 0xB8, 0x00, 0x00, 0x00, // mov ecx, [eax+0B8h]
        0x89, 0x0D, 0x08, 0x10, 0x40, 0x00, // mov [DATA+8], ecx
        0x83, 0x80, 0xB8, 0x00, 0x00, 0x00, 0x02, // add dword [eax+0B8h], 2
    ];

    #[test]
    fn instructions_32_bit_code_may_not_execute_go_to_its_handler() {
        for (instruction, code) in [
            ([0xCD, 0x2E], STATUS_ACCESS_VIOLATION),       // int 2Eh
            ([0x0F, 0x05], STATUS_ILLEGAL_INSTRUCTION),    // syscall
            ([0xF4, 0x90], STATUS_PRIVILEGED_INSTRUCTION), // hlt; nop
        ] {
            for mode in MODES {
                let mut uc = process(&BIT32, &guarded(&instruction));
                // xor eax, eax; ret
                let handler = [&SKIP[..], &[0x31, 0xC0, 0xC3]].concat();
                uc.mem_write(HANDLER, &handler).unwrap();
                uc.reg_write(Register::Esi, 0x1234).unwrap();
                assert_eq!(run(&mut uc, mode), (EventKind::ModuleExit, OUTSIDE));
                let seen = [0, 4, 8].map(|offset| guest::read_u32(&uc, DATA + offset).unwrap());
                assert_eq!(seen, [code, GUARDED, GUARDED]);
                assert_eq!(read_register(&uc, Register::Esi), 0x1234);
            }
        }
    }

    #[test]
    fn int_2e_is_an_access_violation_without_an_address() {
        // As measured on Windows 11: a read of 0xFFFFFFFF.
        #[rustfmt::skip]
        let handler = [
            0x8B, 0x74, 0x24, 0x04, // mov esi, [esp+4]
            0x83, 0xC6, 0x10, // add esi, 10h
            0xBF, 0x00, 0x10, 0x40, 0x00, // mov edi, DATA
            0xA5, 0xA5, 0xA5, // movsd; movsd; movsd
            0x8B, 0x44, 0x24, 0x0C, // mov eax, [esp+0Ch]
            0x83, 0x80, 0xB8, 0x00, 0x00, 0x00, 0x02, // add dword [eax+0B8h], 2
            0x31, 0xC0, // xor eax, eax
            0xC3, // ret
        ];
        for mode in MODES {
            let mut uc = process(&BIT32, &guarded(&[0xCD, 0x2E]));
            uc.mem_write(HANDLER, &handler).unwrap();
            assert_eq!(run(&mut uc, mode), (EventKind::ModuleExit, OUTSIDE));
            let seen = [0, 4, 8].map(|offset| guest::read_u32(&uc, DATA + offset).unwrap());
            assert_eq!(seen, [2, 0, 0xFFFF_FFFF]);
        }
    }

    #[test]
    fn debug_registers_are_zero_until_the_program_sets_a_breakpoint() {
        #[rustfmt::skip]
        let handler = [
            0x8B, 0x44, 0x24, 0x0C, // mov eax, [esp+0Ch]
            0x8B, 0x0D, 0x00, 0x10, 0x40, 0x00, // mov ecx, [DATA]
            0x8B, 0x50, 0x14, // mov edx, [eax+14h]
            0x89, 0x14, 0xCD, 0x08, 0x10, 0x40, 0x00, // mov [ecx*8+DATA+8], edx
            0x8B, 0x50, 0x18, // mov edx, [eax+18h]
            0x89, 0x14, 0xCD, 0x0C, 0x10, 0x40, 0x00, // mov [ecx*8+DATA+0Ch], edx
            0xFF, 0x05, 0x00, 0x10, 0x40, 0x00, // inc dword [DATA]
            0xC7, 0x40, 0x18, 0x01, 0x00, 0x00, 0x00, // mov dword [eax+18h], 1
            0x83, 0x80, 0xB8, 0x00, 0x00, 0x00, 0x02, // add dword [eax+0B8h], 2
            0x31, 0xC0, // xor eax, eax
            0xC3, // ret
        ];
        for mode in MODES {
            // int 2Eh; int 2Eh
            let mut uc = process(&BIT32, &guarded(&[0xCD, 0x2E, 0xCD, 0x2E]));
            uc.mem_write(HANDLER, &handler).unwrap();
            assert_eq!(run(&mut uc, mode), (EventKind::ModuleExit, OUTSIDE));
            let seen = [8, 12, 20].map(|offset| guest::read_u32(&uc, DATA + offset).unwrap());
            assert_eq!(seen, [0, 0, 1]);
        }
    }

    #[test]
    fn an_exception_in_64_bit_code_ends_the_run() {
        let program = in_long_mode(&[0xF4]);
        let halt = program.iter().position(|byte| *byte == 0xF4).unwrap();
        for mode in MODES {
            let mut uc = process(&BIT32, &guarded(&program));
            let end = (EventKind::SingleStepUnsupported, GUARDED + halt as u64);
            assert_eq!(run(&mut uc, mode), end);
        }
    }

    #[test]
    fn an_exception_without_a_handler_ends_the_run_where_it_was_raised() {
        for mode in MODES {
            let mut uc = process(&BIT32, &[0x90, 0xCD, 0x2E]);
            let end = (EventKind::SingleStepUnsupported, IMAGE + 1);
            assert_eq!(run(&mut uc, mode), end);
            let details = &uc.data().stop_reason().unwrap().details;
            assert_eq!(details["error"], "unhandled 32 bit exception 0xC0000005");
        }
    }

    #[test]
    fn a_handler_that_sets_the_trap_flag_keeps_stepping() {
        #[rustfmt::skip]
        let handler = [
            0xFF, 0x05, 0x00, 0x10, 0x40, 0x00, // inc dword [DATA]
            0x83, 0x3D, 0x00, 0x10, 0x40, 0x00, 0x03, // cmp dword [DATA], 3
            0x73, 0x0B, // jae done
            0x8B, 0x44, 0x24, 0x0C, // mov eax, [esp+0Ch]
            0x80, 0x88, 0xC1, 0x00, 0x00, 0x00, 0x01, // or byte [eax+0C1h], 1
            0x31, 0xC0, // done: xor eax, eax
            0xC3, // ret
        ];
        for mode in MODES {
            let mut uc = process(&BIT32, &guarded(&STEP));
            uc.mem_write(HANDLER, &handler).unwrap();
            assert_eq!(run(&mut uc, mode), (EventKind::ModuleExit, OUTSIDE));
            assert_eq!(guest::read_u32(&uc, DATA).unwrap(), 3);
        }
    }
}
