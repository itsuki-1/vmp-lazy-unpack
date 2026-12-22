//! Functions of the protector that do the work of an import.
//!
//! In a program with encrypted resources, the calls that look for resources
//! lead to functions of the protector's runtime. These know the encrypted ones
//! and leave the rest to Windows. So the import that gets to hear a question
//! about another module tells which one the program had called.

use std::time::Duration;

use serde_json::json;
use x86rc_emu::Register;

use crate::api::Call;
use crate::error::Result;
use crate::guest::write_ptr;
use crate::imports::{ImportTarget, StandIn, Symbol};
use crate::report::{to_object, EventKind};
use crate::tracer::{stop, Engine, TimeLimit};
use crate::windows::export_key;

/// Enough to pass a question on. Other functions may wait for something.
const TIME_LIMIT: Duration = Duration::from_secs(2);
const FUNCTION_LIMIT: usize = 16;
/// Distance from the stack of the program, which could still be of use.
const STACK_DISTANCE: u64 = 0x1000;
const ARGUMENT_REGISTERS: [Register; 4] =
    [Register::Rcx, Register::Rdx, Register::R8, Register::R9];
/// What is asked for: a type, a name and so on, in the order of the function.
/// Small numbers like these are never taken for the address of a text.
const QUESTION: [u64; 4] = [0x5A01, 0x5A02, 0x5A03, 0x5A04];
/// Imports that are asked about a module, with the number of arguments.
const RESOURCE_IMPORTS: [(&str, usize); 13] = [
    ("LoadResource", 2),
    ("FindResourceA", 3),
    ("FindResourceW", 3),
    ("FindResourceExA", 4),
    ("FindResourceExW", 4),
    ("LoadStringA", 4),
    ("LoadStringW", 4),
    ("EnumResourceTypesA", 3),
    ("EnumResourceTypesW", 3),
    ("EnumResourceNamesA", 4),
    ("EnumResourceNamesW", 4),
    ("EnumResourceLanguagesA", 5),
    ("EnumResourceLanguagesW", 5),
];

/// A question that a function was asked and may pass on.
pub struct Inquiry {
    /// The module it is about, which is not the program.
    module: u64,
    /// Library and name of the import that does what the function does.
    answer: Option<(String, String)>,
}

/// The import that `QUESTION` was meant for when `name` gets these arguments.
fn asked_import(name: &str, arguments: &[u64]) -> Option<String> {
    if arguments == &QUESTION[..arguments.len()] {
        return Some(name.to_string());
    }
    // Without a language, the name comes before the type.
    let [first, second, ..] = QUESTION;
    let width = name.strip_prefix("FindResourceEx")?;
    return (arguments == [second, first, 0]).then(|| format!("FindResource{}", width));
}

/// Notices an import that gets the question of an inquiry. Returns whether it
/// did, which ends the inquiry.
pub fn observe(uc: &mut Engine, address: u64, target: &ImportTarget) -> bool {
    let tracer = uc.data();
    let (Some(inquiry), (library, Symbol::Name(name))) = (&tracer.inquiry, &target.key) else {
        return false;
    };
    let known = RESOURCE_IMPORTS.iter().find(|(known, _)| known == name);
    let Some(&(_, count)) = known else {
        return false;
    };
    let call = Call {
        arch: tracer.arch,
        argument_base: None,
    };
    let argument = |index: usize| {
        let value = match ARGUMENT_REGISTERS.get(index) {
            Some(register) if tracer.arch.bits == 64 => uc.reg_read(*register),
            _ => call.stack_slot(uc, index as u64),
        };
        return value.unwrap_or(0);
    };
    if argument(0) != inquiry.module {
        return false;
    }
    // Numbers have 32 bits at most, and the rest of a register is undefined.
    let arguments: Vec<u64> = (1..count)
        .map(|index| argument(index) & 0xFFFF_FFFF)
        .collect();
    let Some(answer) = asked_import(name, &arguments) else {
        return false;
    };
    let details = json!({ "import_name": target.label(), "arguments": arguments });
    let answer = (library.clone(), answer);
    if let Some(inquiry) = &mut uc.data_mut().inquiry {
        inquiry.answer = Some(answer);
    }
    stop(uc, EventKind::PassedOnCall, address, to_object(details));
    return true;
}

/// Lets the process start with a call of `function`, which gets the question.
fn prepare_call(uc: &mut Engine, module: u64, stack_pointer: u64) -> Result<()> {
    let arch = uc.data().arch;
    // Calls have the stack aligned before they push the return address.
    let stack = ((stack_pointer - STACK_DISTANCE) & !0xF) - arch.ptr;
    write_ptr(uc, arch, stack, arch.return_sentinel)?;
    let arguments = [module].into_iter().chain(QUESTION);
    for (index, argument) in arguments.enumerate() {
        match ARGUMENT_REGISTERS.get(index) {
            Some(register) if arch.bits == 64 => uc.reg_write(*register, argument)?,
            _ => write_ptr(uc, arch, stack + arch.ptr * (index as u64 + 1), argument)?,
        }
    }
    uc.reg_write(arch.sp, stack)?;
    return Ok(());
}

/// Finds out which of these functions stand in for an import. The runtime of
/// the protector has to be set up, as it is at the entry point of the program.
/// `stack_pointer` is the one the program started with.
pub fn identify(
    uc: &mut Engine,
    functions: impl IntoIterator<Item = u64>,
    stack_pointer: u64,
    emulate: impl Fn(&mut Engine, u64) -> Result<Option<String>>,
) -> Vec<StandIn> {
    let mut found = Vec::new();
    let saved = uc.context_save();
    let tracer = uc.data_mut();
    let Some(&module) = tracer.process.module_bases.get("kernel32.dll") else {
        return found;
    };
    // Restored code stops the emulation for as long as its range is listed.
    let packed_ranges = std::mem::take(&mut tracer.discovery.packed_ranges);
    let stop_reason = tracer.unpack.stop_reason;
    for function in functions.into_iter().take(FUNCTION_LIMIT) {
        let tracer = uc.data_mut();
        tracer.unpack.stop_reason = None;
        tracer.trace.time_limit = Some(TimeLimit::new(TIME_LIMIT));
        tracer.inquiry = Some(Inquiry {
            module,
            answer: None,
        });
        if prepare_call(uc, module, stack_pointer).is_ok() {
            // However this ends, only the answer counts.
            let _ = emulate(uc, function);
        }
        uc.context_restore(&saved);
        let inquiry = uc.data_mut().inquiry.take();
        let Some((library, name)) = inquiry.and_then(|inquiry| inquiry.answer) else {
            continue;
        };
        let process = &uc.data().process;
        let symbol = Symbol::Name(name);
        let export = process
            .module_bases
            .get(&library)
            .and_then(|base| process.export_lookup.get(&(*base, export_key(&symbol))));
        if let Some(&emu_address) = export {
            found.push(StandIn {
                function_rva: function - process.image_start,
                key: (library, symbol),
                emu_address,
            });
        }
    }
    let tracer = uc.data_mut();
    tracer.trace.time_limit = None;
    tracer.unpack.stop_reason = stop_reason;
    tracer.discovery.packed_ranges = packed_ranges;
    return found;
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arch::{Arch, BIT32, BIT64};
    use crate::imports::ImportKey;
    use crate::tracer::testing::{add_import, process, DATA, IMAGE, MODES, OUTSIDE};
    use crate::tracer::{read_register, Discovery};

    const FIND: u64 = IMAGE + 0x100;
    const LOAD: u64 = IMAGE + 0x200;
    const OTHER: u64 = IMAGE + 0x300;
    const FIND_EX: u64 = OUTSIDE + 0x100;
    const LOAD_RESOURCE: u64 = OUTSIDE + 0x110;
    const FIND_PLAIN: u64 = OUTSIDE + 0x120;

    fn key(name: &str) -> ImportKey {
        return ("kernel32.dll".to_string(), Symbol::Name(name.to_string()));
    }

    /// `mov eax, target; jmp eax`, or `call` with a different second operation.
    fn go(arch: &Arch, target: u64, operation: &[u8]) -> Vec<u8> {
        let prefix: &[u8] = if arch.bits == 64 { &[0x48] } else { &[] };
        let address = &target.to_le_bytes()[..arch.ptr_len()];
        return [prefix, &[0xB8], address, operation].concat();
    }

    /// `FindResourceW` of the protector: it passes everything on to the
    /// function that also takes a language and wants the type first.
    fn find_resource(arch: &Arch, target: u64) -> Vec<u8> {
        if arch.bits == 64 {
            // xor r9, r9; xchg r8, rdx
            let swap = [0x4D, 0x31, 0xC9, 0x49, 0x87, 0xD0];
            return [&swap[..], &go(arch, target, &[0xFF, 0xE0])].concat();
        }
        #[rustfmt::skip]
        let push = [
            0x6A, 0x00, // push 0
            0xFF, 0x74, 0x24, 0x0C, // push dword [esp+0Ch]
            0xFF, 0x74, 0x24, 0x14, // push dword [esp+14h]
            0xFF, 0x74, 0x24, 0x10, // push dword [esp+10h]
        ];
        let call = go(arch, target, &[0xFF, 0xD0, 0xC2, 0x0C, 0x00]);
        return [&push[..], &call].concat();
    }

    /// A process with functions of the protector and the exports they use.
    fn protected(arch: &'static Arch) -> Engine {
        let mut uc = process(arch, &[0xC3]);
        uc.mem_write(FIND, &find_resource(arch, FIND_EX)).unwrap();
        let load = go(arch, LOAD_RESOURCE, &[0xFF, 0xE0]);
        uc.mem_write(LOAD, &load).unwrap();
        let exports = [
            ("FindResourceExW", FIND_EX),
            ("LoadResource", LOAD_RESOURCE),
            ("FindResourceW", FIND_PLAIN),
        ];
        for (name, address) in exports {
            add_import(&mut uc, address, "kernel32.dll", name);
            let process = &mut uc.data_mut().process;
            let export = (OUTSIDE, export_key(&key(name).1));
            process.export_lookup.insert(export, address);
        }
        let bases = &mut uc.data_mut().process.module_bases;
        bases.insert("kernel32.dll".to_string(), OUTSIDE);
        return uc;
    }

    #[test]
    fn functions_are_known_by_what_they_pass_on() {
        for arch in [&BIT64, &BIT32] {
            for mode in MODES {
                let mut uc = protected(arch);
                uc.mem_write(OTHER, &[0x31, 0xC0, 0xC3]).unwrap(); // xor eax, eax; ret
                uc.data_mut().discovery = Discovery {
                    packed_ranges: vec![(IMAGE, DATA, ".text".to_string())],
                    ..Discovery::default()
                };
                let stack = read_register(&uc, arch.sp);
                let found = identify(&mut uc, [OTHER, FIND, LOAD, DATA + 0x800], stack, mode);
                let stand_in = |function: u64, name: &str, emu_address: u64| StandIn {
                    function_rva: function - IMAGE,
                    key: key(name),
                    emu_address,
                };
                let expected = [
                    stand_in(FIND, "FindResourceW", FIND_PLAIN),
                    stand_in(LOAD, "LoadResource", LOAD_RESOURCE),
                ];
                assert_eq!(found, expected);
                // The process is as before for whoever needs it next.
                assert_eq!(read_register(&uc, arch.sp), stack);
                assert_eq!(uc.data().discovery.packed_ranges.len(), 1);
                assert!(uc.data().unpack.stop_reason.is_none());
                assert!(uc.data().inquiry.is_none());
            }
        }
    }

    #[test]
    fn a_function_that_asks_for_something_else_is_no_stand_in() {
        // mov edx, 7; then on to LoadResource
        let code = [
            &[0xBA, 7, 0, 0, 0][..],
            &go(&BIT64, LOAD_RESOURCE, &[0xFF, 0xE0]),
        ]
        .concat();
        for mode in MODES {
            let mut uc = protected(&BIT64);
            uc.mem_write(OTHER, &code).unwrap();
            let stack = read_register(&uc, Register::Rsp);
            assert!(identify(&mut uc, [OTHER], stack, mode).is_empty());
        }
    }

    #[test]
    fn the_arguments_tell_the_import() {
        let [a, b, c, d] = QUESTION;
        for (import, arguments, asked) in [
            ("FindResourceExW", vec![b, a, 0], Some("FindResourceW")),
            ("FindResourceExA", vec![b, a, 0], Some("FindResourceA")),
            ("FindResourceExW", vec![a, b, c], Some("FindResourceExW")),
            ("FindResourceW", vec![a, b], Some("FindResourceW")),
            ("LoadStringA", vec![a, b, c], Some("LoadStringA")),
            (
                "EnumResourceLanguagesW",
                vec![a, b, c, d],
                Some("EnumResourceLanguagesW"),
            ),
            ("FindResourceExW", vec![b, a, c], None),
            ("LoadResource", vec![b], None),
            ("EnumResourceNamesW", vec![b, a, 0], None),
        ] {
            assert_eq!(asked_import(import, &arguments).as_deref(), asked);
        }
    }
}
