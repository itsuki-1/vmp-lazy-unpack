use std::time::Duration;

use serde_json::json;
use x86rc_emu::HookId;

use crate::error::Result;
use crate::report::{to_object, EventKind};
use crate::tracer::{read_register, stop, Engine, TimeLimit};

/// Where the program itself starts.
#[derive(Clone, Debug, PartialEq)]
pub enum Entry {
    Program(u64),
    /// Code of the protector entered like an entry point, which is what a
    /// protected one looks like.
    Protected(u64),
    /// Not found, with what ended the search.
    Unknown(String),
}

fn at_entry_stack(uc: &Engine, stack_pointer: u64) -> bool {
    return read_register(uc, uc.data().arch.sp) == stack_pointer;
}

fn entry_at(uc: &Engine, address: u64) -> Entry {
    let range = uc.data().discovery.protector_code;
    if range.is_some_and(|(start, end)| start <= address && address < end) {
        return Entry::Protected(address);
    }
    return Entry::Program(address);
}

fn watch_restored_code(uc: &mut Engine, stack_pointer: u64) -> Vec<HookId> {
    let ranges: Vec<(u64, u64)> = uc
        .data()
        .discovery
        .packed_ranges
        .iter()
        .map(|(start, end, _)| (*start, *end))
        .collect();
    return ranges
        .into_iter()
        .map(|(start, end)| {
            uc.add_block_hook(start, end - 1, move |uc: &mut Engine, address, _| {
                if at_entry_stack(uc, stack_pointer) {
                    let details = to_object(json!({ "stack_pointer": stack_pointer }));
                    stop(uc, EventKind::OriginalEntry, address, details);
                }
                return Ok(());
            })
        })
        .collect();
}

/// Runs on from the first restored code to the entry point of the program.
///
/// The first restored code is often not the program: the unpacker calls the
/// runtime of the protector, and may run pieces of it parked in the code
/// section, before it hands over. Only the entry point is entered with the
/// stack pointer the process started with, since everything else is called.
/// The first such code counts: when it is protected, it may jump on to code of
/// the program that gets the same stack.
///
/// This changes the memory of the process, so the dump has to be taken first.
/// A program that is still not reached after `time` waits for something the
/// model lacks.
pub fn find(
    uc: &mut Engine,
    stack_pointer: u64,
    time: Duration,
    emulate: impl FnOnce(&mut Engine, u64) -> Result<Option<String>>,
) -> Entry {
    let Some(address) = uc.data().stop_reason().map(|event| event.address) else {
        return Entry::Unknown("no restored code".to_string());
    };
    if at_entry_stack(uc, stack_pointer) {
        return entry_at(uc, address);
    }
    let hooks = watch_restored_code(uc, stack_pointer);
    let tracer = uc.data_mut();
    // Restored code stops the emulation for as long as its range is listed.
    let packed_ranges = std::mem::take(&mut tracer.discovery.packed_ranges);
    tracer.unpack.stop_reason = None;
    tracer.trace.time_limit = Some(TimeLimit::new(time));
    tracer.entry_search = true;
    let outcome = emulate(uc, address);
    for hook in hooks {
        let _ = uc.remove_hook(hook);
    }
    let tracer = uc.data_mut();
    tracer.discovery.packed_ranges = packed_ranges;
    tracer.trace.time_limit = None;
    tracer.entry_search = false;
    let stopped = uc.data().stop_reason();
    if let Some(event) = stopped.filter(|event| event.kind == EventKind::OriginalEntry) {
        return entry_at(uc, event.address);
    }
    return Entry::Unknown(match outcome {
        Ok(Some(failure)) => failure,
        Err(failure) => failure.0,
        Ok(None) => stopped.map_or("emulation ended".to_string(), |event| event.describe()),
    });
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use x86rc_emu::Permission;

    use super::*;
    use crate::arch::{Arch, BIT32, BIT64};
    use crate::imports::{ImportTarget, Symbol};
    use crate::testing::engine;
    use crate::tracer::{page_trap, single_step, Discovery};

    const BASE: u64 = 0x1000_0000;
    const PROGRAM: u64 = BASE + 0x1000;
    const PROTECTOR: u64 = BASE + 0x2000;
    const LOADER: u64 = BASE + 0x3000;

    type Emulate = fn(&mut Engine, u64) -> Result<Option<String>>;
    const MODES: [Emulate; 2] = [page_trap::run, single_step::run];

    /// `call` or `jmp` from `at` to `target`.
    fn branch(opcode: u8, at: u64, target: u64) -> Vec<u8> {
        let mut code = vec![opcode];
        code.extend((target.wrapping_sub(at + 5) as u32).to_le_bytes());
        return code;
    }

    fn call(at: u64, target: u64) -> Vec<u8> {
        return branch(0xE8, at, target);
    }

    fn jump(at: u64, target: u64) -> Vec<u8> {
        return branch(0xE9, at, target);
    }

    /// Runs an image whose program and protector sections are restored up to
    /// the first code in one of them, then looks for the entry point.
    fn search(arch: &'static Arch, emulate: Emulate, code: &[(u64, Vec<u8>)]) -> Entry {
        let mut uc = engine(arch);
        uc.mem_map(BASE, 0x4000, Permission::ALL).unwrap();
        for (address, _) in code.iter().filter(|(address, _)| *address >= BASE + 0x4000) {
            // an export without a model
            uc.mem_map(*address, 0x1000, Permission::ALL).unwrap();
            let key = ("lib.dll".to_string(), Symbol::Name("Unknown".to_string()));
            let target = Rc::new(ImportTarget { key, handler: None });
            uc.data_mut().imports.targets.insert(*address, target);
        }
        for (address, bytes) in code {
            uc.mem_write(*address, bytes).unwrap();
        }
        let packed = |start: u64, name: &str| (start, start + 0x1000, name.to_string());
        let tracer = uc.data_mut();
        tracer.process.image_start = BASE;
        tracer.process.image_end = BASE + 0x4000;
        tracer.discovery = Discovery {
            entry_address: LOADER,
            packed_ranges: vec![packed(PROGRAM, ".text"), packed(PROTECTOR, ".vmp0")],
            protector_code: Some((PROTECTOR, PROTECTOR + 0x1000)),
            ..Discovery::default()
        };
        let stack_pointer = uc.reg_read(arch.sp).unwrap();
        assert_eq!(emulate(&mut uc, LOADER).unwrap(), None);
        assert!(uc.data().stopped());
        let entry = find(&mut uc, stack_pointer, Duration::from_secs(30), emulate);
        assert_eq!(uc.data().discovery.packed_ranges.len(), 2);
        return entry;
    }

    #[test]
    fn a_jump_out_of_the_unpacker_is_the_entry() {
        for arch in [&BIT64, &BIT32] {
            for emulate in MODES {
                let code = [(LOADER, jump(LOADER, PROGRAM + 0x10))];
                assert_eq!(search(arch, emulate, &code), Entry::Program(PROGRAM + 0x10));
            }
        }
    }

    #[test]
    fn called_code_is_not_the_entry() {
        // The unpacker calls the runtime of the protector, which calls a piece
        // of itself next to the entry point, on the same page.
        for arch in [&BIT64, &BIT32] {
            for emulate in MODES {
                let mut loader = call(LOADER, PROTECTOR);
                loader.extend(jump(LOADER + 5, PROGRAM + 0x20));
                let mut protector = call(PROTECTOR, PROGRAM);
                protector.push(0xC3);
                let code = [
                    (LOADER, loader),
                    (PROTECTOR, protector),
                    (PROGRAM, vec![0xC3]),
                    (PROGRAM + 0x20, vec![0xC3]),
                ];
                assert_eq!(search(arch, emulate, &code), Entry::Program(PROGRAM + 0x20));
            }
        }
    }

    #[test]
    fn unknown_calls_do_not_end_the_search() {
        const EXPORT: u64 = 0x7000_0000;
        let mut protector = call(PROTECTOR, EXPORT);
        protector.push(0xC3);
        let mut loader = call(LOADER, PROTECTOR);
        loader.extend(jump(LOADER + 5, PROGRAM));
        let code = [
            (LOADER, loader),
            (PROTECTOR, protector),
            (EXPORT, vec![0xC3]),
        ];
        for (arch, found) in [(&BIT64, true), (&BIT32, false)] {
            let entry = search(arch, page_trap::run, &code);
            assert_eq!(entry == Entry::Program(PROGRAM), found, "{:?}", entry);
        }
    }

    #[test]
    fn a_protected_entry_is_told_apart() {
        for arch in [&BIT64, &BIT32] {
            for emulate in MODES {
                // int3 ends the search without reaching the program
                let code = [
                    (LOADER, jump(LOADER, PROTECTOR + 0x40)),
                    (PROTECTOR + 0x40, vec![0xCC]),
                ];
                assert_eq!(
                    search(arch, emulate, &code),
                    Entry::Protected(PROTECTOR + 0x40)
                );
            }
        }
    }

    #[test]
    fn a_protected_entry_counts_before_the_code_it_goes_on_to() {
        // Like the entry point of a compiler, the protected one calls a
        // function and then jumps to another, which gets its stack.
        for arch in [&BIT64, &BIT32] {
            for emulate in MODES {
                let entry = PROTECTOR + 0x40;
                let mut protected = call(entry, PROGRAM);
                protected.extend(jump(entry + 5, PROGRAM + 0x20));
                // The runtime of the protector may have run on the same page.
                let mut after_runtime = call(LOADER, PROTECTOR);
                after_runtime.extend(jump(LOADER + 5, entry));
                for loader in [jump(LOADER, entry), after_runtime] {
                    let code = [
                        (LOADER, loader),
                        (PROTECTOR, vec![0xC3]),
                        (entry, protected.clone()),
                        (PROGRAM, vec![0xC3]),
                        (PROGRAM + 0x20, vec![0xC3]),
                    ];
                    assert_eq!(search(arch, emulate, &code), Entry::Protected(entry));
                }
            }
        }
    }

    #[test]
    fn a_failed_search_says_what_ended_it() {
        for arch in [&BIT64, &BIT32] {
            for emulate in MODES {
                let code = [(LOADER, call(LOADER, PROTECTOR)), (PROTECTOR, vec![0xCC])];
                let Entry::Unknown(reason) = search(arch, emulate, &code) else {
                    panic!("found an entry that is not there");
                };
                assert!(
                    reason.starts_with("unhandled_interrupt at 0x10002001"),
                    "{}",
                    reason
                );
            }
        }
    }
}
