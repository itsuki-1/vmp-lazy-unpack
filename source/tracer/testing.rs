use std::rc::Rc;

use x86rc_emu::{Permission, Register};

use crate::api::{self, emulate_import, Call};
use crate::arch::{Arch, BIT32, BIT64};
use crate::catalog::Catalog;
use crate::error::Result;
use crate::guest::write_u32;
use crate::imports::{ImportTarget, Symbol};
use crate::report::EventKind;
use crate::testing::place;
use crate::tracer::{bit32, page_trap, single_step, Engine, Syscall, Tracer};
use crate::windows::bit32::wow64::prepare_user_mode;
use crate::windows::{new_engine, KUSER_SHARED_DATA_BASE, PAGE_SIZE};

/// The image of a test process and a page of data in it.
pub const IMAGE: u64 = 0x40_0000;
pub const DATA: u64 = IMAGE + PAGE_SIZE;
const IMAGE_SIZE: u64 = 4 * PAGE_SIZE;
/// Memory outside the image.
pub const OUTSIDE: u64 = 0x50_0000;
/// Ends a program by returning to `OUTSIDE`, in 32-bit and in 64-bit code.
pub const LEAVE: [u8; 6] = [0x68, 0x00, 0x00, 0x50, 0x00, 0xC3];

type Run = fn(&mut Engine, u64) -> Result<Option<String>>;
/// The default mode and `--single_step`.
pub const MODES: [Run; 2] = [page_trap::run, single_step::run];

/// A process that has `code` at the start of its image. A 32-bit one runs on
/// 64-bit Windows, so it can switch to 64-bit code.
pub fn process(arch: &'static Arch, code: &[u8]) -> Engine {
    let tracer = Tracer::new(arch, Rc::new(Catalog::empty(arch)), None);
    let mut uc = new_engine(&BIT64, tracer);
    let mut regions = vec![
        (IMAGE, IMAGE_SIZE),
        (OUTSIDE, PAGE_SIZE),
        (arch.stack_base, arch.stack_size),
        (arch.emu_heap_base, arch.emu_heap_size),
    ];
    if arch.bits == 32 {
        let pages = [KUSER_SHARED_DATA_BASE, arch.return_sentinel, arch.teb_base];
        regions.extend(pages.map(|page| (page, PAGE_SIZE)));
    }
    for (base, size) in regions {
        uc.mem_map(base, size, Permission::ALL).unwrap();
    }
    uc.mem_write(IMAGE, code).unwrap();
    let stack = arch.stack_base + arch.stack_size / 2;
    if arch.bits == 32 {
        bit32::state(uc.data_mut()).wow64 = true;
        prepare_user_mode(&mut uc, stack, true).unwrap();
        let limits = [arch.stack_base + arch.stack_size, arch.stack_base];
        for (offset, limit) in [4, 8].into_iter().zip(limits) {
            write_u32(&mut uc, BIT32.teb_base + offset, limit).unwrap();
        }
    }
    uc.reg_write(arch.sp, stack).unwrap();
    uc.reg_write(Register::Eflags, 0x202).unwrap();
    let tracer = uc.data_mut();
    tracer.process.image_start = IMAGE;
    tracer.process.image_end = IMAGE + IMAGE_SIZE;
    tracer.discovery.entry_address = IMAGE;
    tracer.trace.keep_events = true;
    return uc;
}

/// Runs the program and returns the kind and the address of what ended it.
pub fn run(uc: &mut Engine, mode: Run) -> (EventKind, u64) {
    assert_eq!(mode(uc, IMAGE).unwrap(), None);
    let event = uc.data().stop_reason().unwrap();
    return (event.kind, event.address);
}

pub fn add_syscall(uc: &mut Engine, number: u64, name: &str) {
    let handler = api::handler(&uc.data().platform, &name.to_lowercase());
    let names = vec![name.to_string()];
    let syscall = Rc::new(Syscall { names, handler });
    let catalog = &mut uc.data_mut().imports.syscall_catalog;
    catalog.insert(number, syscall);
}

/// Makes `address` the function `name` of `module`.
pub fn add_import(uc: &mut Engine, address: u64, module: &str, name: &str) {
    let handler = api::handler(&uc.data().platform, &name.to_lowercase());
    let key = (module.to_string(), Symbol::Name(name.to_string()));
    let target = Rc::new(ImportTarget { key, handler });
    uc.data_mut().imports.targets.insert(address, target);
}

/// `code` between the switch from 32-bit to 64-bit mode and the one back.
pub fn in_long_mode(code: &[u8]) -> Vec<u8> {
    #[rustfmt::skip]
    let enter = [
        0x6A, 0x33, // push 33h
        0xE8, 0x00, 0x00, 0x00, 0x00, // call next
        0x83, 0x04, 0x24, 0x05, // add dword [esp], 5
        0xCB, // retf
    ];
    #[rustfmt::skip]
    let leave = [
        0xE8, 0x00, 0x00, 0x00, 0x00, // call next
        0xC7, 0x44, 0x24, 0x04, 0x23, 0x00, 0x00, 0x00, // mov dword [rsp+4], 23h
        0x83, 0x04, 0x24, 0x0D, // add dword [rsp], 0Dh
        0xCB, // retf
    ];
    return [&enter, code, &leave].concat();
}

/// Makes a system call the way 64-bit code does, whatever the process is.
pub fn call_native(uc: &mut Engine, name: &str, arguments: &[u64]) -> Option<u64> {
    let stack: Vec<u8> = arguments
        .iter()
        .flat_map(|value| value.to_le_bytes())
        .collect();
    let call = Call {
        arch: &BIT64,
        argument_base: Some(place(uc, &stack)),
    };
    let handler = api::handler(&uc.data().platform, name);
    let reply = emulate_import(uc, handler, None, call).unwrap();
    return reply.result.value();
}
