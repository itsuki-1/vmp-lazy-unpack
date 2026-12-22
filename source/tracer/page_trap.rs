use std::cell::RefCell;
use std::collections::BTreeSet;
use std::rc::Rc;
use std::time::Duration;

use x86rc_emu::{Access, HookId, InstructionHook, MemoryHook, Permission, StopReason};

use crate::arch::Arch;
use crate::error::Result;
use crate::tracer::blocks::{is_interesting, on_block};
use crate::tracer::single_step::{finish, install_common};
use crate::tracer::loader::is_followed;
use crate::tracer::{is_mapped, map_step_area, traps, Engine, Platform, Tracer};
use crate::windows::bit32::wow64::WOW64_CALL;
use crate::windows::{round_down, round_up, PAGE_SIZE};

pub const TIME_LIMIT_REACHED: &str = "time limit reached";

type Trap = (Access, u64, usize, i64);

/// The addresses of modelled modules. More modules than this would only be
/// slower.
fn module_space(arch: &Arch) -> (u64, u64) {
    const MODULE_COUNT: u64 = 0x7F;
    let start = arch.emu_module_base;
    return (start, start + MODULE_COUNT * arch.emu_module_stride);
}

fn in_module_space(tracer: &Tracer, address: u64) -> bool {
    let (start, end) = module_space(tracer.arch);
    return start <= address && address < end;
}

fn strip_executable(uc: &mut Engine) -> Result<()> {
    let tracer = uc.data();
    let (image_start, image_end) = tracer.image_range();
    let sentinel_page = matches!(tracer.platform, Platform::Bit32(_))
        .then_some(round_down(tracer.arch.return_sentinel, PAGE_SIZE));
    for region in uc.mem_regions() {
        let size = region.end - region.begin + 1;
        let keep = !region.permission.contains(Permission::EXEC)
            || (region.end >= image_start && region.begin < image_end)
            || is_followed(uc.data(), region.begin)
            || (uc.data().is_dumped() && in_module_space(uc.data(), region.begin))
            || (sentinel_page == Some(region.begin) && size == PAGE_SIZE);
        if !keep {
            uc.mem_protect(
                region.begin,
                size,
                region.permission.without(Permission::EXEC),
            )?;
        }
    }
    return Ok(());
}

fn protect(uc: &mut Engine) -> Result<()> {
    map_step_area(uc, Permission::READ | Permission::WRITE)?;
    let discovery = &uc.data().discovery;
    let ranges: Vec<(u64, u64)> = discovery
        .packed_ranges
        .iter()
        .chain(&discovery.loader_exit_ranges)
        .map(|(start, end, _)| (*start, *end))
        .collect();
    for (start, end) in ranges {
        let (first, last) = (round_down(start, PAGE_SIZE), round_up(end, PAGE_SIZE));
        if last > first {
            uc.mem_protect(first, last - first, Permission::READ | Permission::WRITE)?;
        }
    }
    return Ok(());
}

fn block(uc: &mut Engine, address: u64) {
    uc.data_mut().trace.blocks += 1;
    on_block(uc, address);
}

fn may_run(tracer: &Tracer, address: u64) -> bool {
    return tracer.in_module(address) || is_followed(tracer, address);
}

fn make_executable(uc: &mut Engine, address: u64) -> x86rc_emu::Result<()> {
    return uc.mem_protect(round_down(address, PAGE_SIZE), PAGE_SIZE, Permission::ALL);
}

/// Lets a page of the image run that is entered for the first time, if there is
/// nothing to look at. This happens thousands of times. Leaving the emulator
/// for it is slow, above all with a time limit: that takes a new thread for
/// each start, which has to wait for a processor when the computer is busy.
fn enter_page(uc: &mut Engine, access: Access, address: u64) -> x86rc_emu::Result<bool> {
    let tracer = uc.data();
    let first_entry = access == Access::FetchProtected
        && tracer.in_module(address)
        && uc.reg_read(tracer.arch.ip)? == address
        && !is_interesting(uc, address);
    if first_entry {
        uc.data_mut().trace.blocks += 1;
        make_executable(uc, address)?;
    }
    return Ok(first_entry);
}

fn dispatch(uc: &mut Engine, (access, address, size, value): Trap) -> Result<()> {
    let fetch = matches!(access, Access::FetchProtected | Access::FetchUnmapped);
    if !fetch || !is_mapped(uc, address) {
        traps::on_invalid_memory(uc, access, address, size, value);
        return Ok(());
    }
    let ip = uc.reg_read(uc.data().arch.ip)?;
    if ip != address {
        // The fetch belongs to an instruction that starts on the previous
        // page, so it is not a block entry. Retrying without making the page
        // executable would fault on the same fetch forever.
        if may_run(uc.data(), ip) && may_run(uc.data(), address) {
            make_executable(uc, address)?;
        } else {
            traps::on_invalid_memory(uc, access, address, size, value);
        }
        return Ok(());
    }
    block(uc, address);
    let ip = uc.reg_read(uc.data().arch.ip)?;
    if !uc.data().stopped() && ip == address {
        if may_run(uc.data(), address) {
            make_executable(uc, address)?;
        } else {
            traps::on_invalid_memory(uc, access, address, size, value);
        }
    }
    return Ok(());
}

fn exit_points(uc: &Engine) -> BTreeSet<u64> {
    let tracer = uc.data();
    let discovery = &tracer.discovery;
    let mut points = BTreeSet::from([discovery.entry_address]);
    // The emulator copies on the stack itself, only slower. That is still
    // faster than to leave it with a time limit.
    if !tracer.is_dumped() {
        points.extend(discovery.stack_copy_candidates.iter().copied());
    }
    if let Platform::Bit32(_) = tracer.platform {
        // Breakpoints stand for the WoW64 gate and for the caller of the
        // entry point. Their page stays executable, so reaching them is no
        // fetch fault.
        points.extend([WOW64_CALL, tracer.arch.return_sentinel]);
    }
    return points;
}

fn set_exits(uc: &mut Engine, points: &BTreeSet<u64>) {
    uc.set_exits(&points.iter().copied().collect::<Vec<_>>());
}

/// How long the emulator may run at a time, if that is limited.
pub fn remaining_time(uc: &mut Engine) -> Option<Duration> {
    let limit = uc.data_mut().trace.time_limit.as_mut()?;
    return Some(limit.next_step());
}

fn drive(uc: &mut Engine, entry: u64, trap: &RefCell<Option<Trap>>) -> Result<Option<String>> {
    let mut points = exit_points(uc);
    set_exits(uc, &points);
    protect(uc)?;
    let arch = uc.data().arch;
    let mut address = entry;
    while !uc.data().stopped() {
        // Followed memory stays executable, so entering an image in it is no
        // fetch fault.
        let entries = uc.data().unpack.image_entries.clone();
        if entries.iter().any(|entry| !points.contains(entry)) {
            points.extend(entries);
            set_exits(uc, &points);
        }
        strip_executable(uc)?;
        *trap.borrow_mut() = None;
        let remaining = remaining_time(uc);
        if remaining == Some(Duration::ZERO) {
            return Ok(Some(TIME_LIMIT_REACHED.to_string()));
        }
        match uc.emu_start(address, None, remaining, None) {
            Ok(StopReason::Halted) => traps::on_halt(uc),
            Err(failure) if !uc.data().stopped() => {
                let Some(captured) = trap.borrow_mut().take() else {
                    return Ok(Some(failure.to_string()));
                };
                dispatch(uc, captured)?;
            }
            _ => {}
        }
        if uc.data().failure.is_some() {
            return Ok(None);
        }
        address = uc.reg_read(arch.ip)?;
        if !uc.data().stopped() && points.contains(&address) {
            let previous = address;
            block(uc, address);
            address = uc.reg_read(arch.ip)?;
            if !uc.data().stopped() && address == previous {
                points.remove(&previous);
                set_exits(uc, &points);
            }
        }
    }
    return Ok(None);
}

/// Serves calls of modelled functions without leaving the emulator. That is
/// slow, see `enter_page`, and only needed to notice code outside the image,
/// which no longer matters once the image is dumped.
fn serve_calls_inside(uc: &mut Engine, handles: &mut Vec<HookId>) -> Result<()> {
    let (start, end) = module_space(uc.data().arch);
    for region in uc.mem_regions() {
        if in_module_space(uc.data(), region.begin) {
            let size = region.end - region.begin + 1;
            let permission = region.permission | Permission::EXEC;
            uc.mem_protect(region.begin, size, permission)?;
        }
    }
    handles.push(uc.add_block_hook(start, end - 1, |uc: &mut Engine, address, _| {
        block(uc, address);
        Ok(())
    }));
    return Ok(());
}

/// Leaves the emulator after each system call. The calls are served inside of
/// it, and code they make executable or map would run without a trap.
fn stop_after_system_calls(uc: &mut Engine, handles: &mut Vec<HookId>) {
    for instruction in [InstructionHook::Syscall, InstructionHook::Sysenter] {
        handles.push(uc.add_instruction_hook(instruction, |uc: &mut Engine| {
            uc.emu_stop();
            Ok(false)
        }));
    }
    handles.push(uc.add_interrupt_hook(|uc: &mut Engine, _| {
        uc.emu_stop();
        Ok(true)
    }));
}

pub fn run(uc: &mut Engine, entry: u64) -> Result<Option<String>> {
    let trap: Rc<RefCell<Option<Trap>>> = Rc::new(RefCell::new(None));
    let mut handles = Vec::new();
    install_common(uc, &mut handles);
    let prepared = if uc.data().is_dumped() {
        serve_calls_inside(uc, &mut handles)
    } else {
        stop_after_system_calls(uc, &mut handles);
        Ok(())
    };
    let captured = trap.clone();
    handles.push(uc.add_mem_hook(
        MemoryHook::Invalid,
        1,
        0,
        move |uc: &mut Engine, access, address, size, value| {
            if enter_page(uc, access, address)? {
                return Ok(true);
            }
            *captured.borrow_mut() = Some((access, address, size, value));
            Ok(false)
        },
    ));
    let outcome = prepared.and_then(|_| drive(uc, entry, &trap));
    finish(uc, handles, outcome)
}

#[cfg(test)]
mod tests {
    use x86rc_emu::Register;

    use crate::arch::{Arch, BIT32, BIT64};
    use crate::guest::{write_ptr, write_u32};
    use crate::report::EventKind;
    use crate::testing::call;
    use crate::tracer::read_register;
    use crate::tracer::testing::{add_syscall, process, run, DATA, LEAVE, MODES, OUTSIDE};
    use crate::windows::constants::{PAGE_READWRITE, STATUS_INVALID_HANDLE};

    const PAYLOAD: u64 = 0x3000_0000;

    /// Runs `protect`, which has to make the page at `PAYLOAD` executable, and
    /// expects the jump there to be noticed.
    fn notices_the_payload(arch: &'static Arch, protect: &[u8]) {
        // mov eax, PAYLOAD; jmp rax
        let enter = [0xB8, 0x00, 0x00, 0x00, 0x30, 0xFF, 0xE0];
        for mode in MODES {
            let mut uc = process(arch, &[protect, &enter].concat());
            let request = [PAYLOAD, 0x1000, 0x3000, PAGE_READWRITE.into()];
            assert_eq!(call(&mut uc, "virtualalloc", &request), Some(PAYLOAD));
            uc.mem_write(PAYLOAD, &LEAVE).unwrap();
            write_ptr(&mut uc, arch, DATA, PAYLOAD).unwrap();
            write_u32(&mut uc, DATA + 8, 0x1000).unwrap();
            add_syscall(&mut uc, 0x50, "NtProtectVirtualMemory");
            // The payload only leaves again, so what counts is that it was
            // seen on the way.
            assert_eq!(run(&mut uc, mode), (EventKind::ModuleExit, OUTSIDE));
            let seen = &uc.data().unpack.followed;
            assert_eq!(seen[..], [(PAYLOAD, PAYLOAD + 0x1000)]);
        }
    }

    #[test]
    fn memory_an_inline_system_call_makes_executable_is_watched() {
        #[rustfmt::skip]
        let protect = [
            0x48, 0x83, 0xEC, 0x38, // sub rsp, 38h
            0x49, 0xC7, 0xC2, 0xFF, 0xFF, 0xFF, 0xFF, // mov r10, -1
            0xBA, 0x00, 0x10, 0x40, 0x00, // mov edx, DATA
            0x41, 0xB8, 0x08, 0x10, 0x40, 0x00, // mov r8d, DATA + 8
            0x41, 0xB9, 0x40, 0x00, 0x00, 0x00, // mov r9d, 40h
            0x48, 0xC7, 0x44, 0x24, 0x28, 0x10, 0x10, 0x40, 0x00, // mov qword [rsp+28h], DATA + 10h
            0xB8, 0x50, 0x00, 0x00, 0x00, // mov eax, 50h
            0x0F, 0x05, // syscall
        ];
        notices_the_payload(&BIT64, &protect);
    }

    #[test]
    fn memory_a_32_bit_system_call_makes_executable_is_watched() {
        #[rustfmt::skip]
        let arguments = [
            0x68, 0x10, 0x10, 0x40, 0x00, // push DATA + 10h
            0x6A, 0x40, // push 40h
            0x68, 0x08, 0x10, 0x40, 0x00, // push DATA + 8
            0x68, 0x00, 0x10, 0x40, 0x00, // push DATA
            0x6A, 0xFF, // push -1
            0x6A, 0x00, // push 0, the return address of the function in ntdll
            0xB8, 0x50, 0x00, 0x00, 0x00, // mov eax, 50h
        ];
        let wow64_gate = [0x64, 0xFF, 0x15, 0xC0, 0x00, 0x00, 0x00]; // call dword fs:[0C0h]
        let fast_gate = [0xFF, 0x15, 0x00, 0x03, 0xFE, 0x7F]; // call dword [7FFE0300h]
        for gate in [&wow64_gate[..], &fast_gate] {
            notices_the_payload(&BIT32, &[&arguments, gate].concat());
        }
    }

    #[test]
    fn the_wow64_gate_is_a_system_call_in_both_modes() {
        #[rustfmt::skip]
        let close = [
            0x68, 0x34, 0x12, 0x00, 0x00, // push 1234h
            0x6A, 0x00, // push 0, the return address of the function in ntdll
            0xB8, 0x0F, 0x00, 0x00, 0x00, // mov eax, 0Fh
            0x64, 0xFF, 0x15, 0xC0, 0x00, 0x00, 0x00, // call dword fs:[0C0h]
            0x83, 0xC4, 0x08, // add esp, 8
        ];
        for mode in MODES {
            // Twice, as a gate that was used once must not be forgotten.
            let mut uc = process(&BIT32, &[&close[..], &close, &LEAVE].concat());
            add_syscall(&mut uc, 0xF, "NtClose");
            assert_eq!(run(&mut uc, mode), (EventKind::ModuleExit, OUTSIDE));
            let status = read_register(&uc, Register::Eax);
            assert_eq!(status, STATUS_INVALID_HANDLE);
        }
    }

    #[test]
    fn returning_from_the_entry_point_ends_the_process() {
        // push 7FFF1000h; ret
        let program = [0x68, 0x00, 0x10, 0xFF, 0x7F, 0xC3];
        for mode in MODES {
            let mut uc = process(&BIT32, &program);
            let end = (EventKind::ProcessExit, BIT32.return_sentinel);
            assert_eq!(run(&mut uc, mode), end);
        }
    }
}
