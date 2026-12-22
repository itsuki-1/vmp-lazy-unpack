use serde_json::json;

use crate::api::common::set_error;
use crate::api::text::{self, CodePage};
use crate::api::{entry, Arguments, Call, Handler, Reply};
use crate::error::Result;
use crate::guest::{read_units, utf16_bytes, write_u32_if_set};
use crate::report::to_object;
use crate::tracer::Engine;
use crate::windows::constants::{ERROR_INSUFFICIENT_BUFFER, ERROR_INVALID_HANDLE};

const WINDOW_STATION: u64 = 0x64;
const UOI_FLAGS: u64 = 1;
const UOI_NAME: u64 = 2;
const UOI_TYPE: u64 = 3;
/// `USEROBJECTFLAGS` of a station the user sees. A program that finds another
/// one takes itself for a service and shows nothing.
const VISIBLE: [u8; 12] = [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0];

const TEXT_LIMIT: usize = 0x4000;
const TYPE_MASK: u64 = 0xF;
/// The button pressed in each type of message box, one that lets the program
/// go on: OK, OK, ignore, yes, yes, cancel instead of retry, continue.
const ANSWERS: [u64; 7] = [1, 1, 5, 6, 6, 2, 11];

fn get_user_object_information(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let (kind, output, length) = (args.dword(1), args[2], args.dword(3));
    let needed = call.stack_slot(uc, 4)?;
    if args[0] != WINDOW_STATION {
        return set_error(uc, ERROR_INVALID_HANDLE, 0);
    }
    let info = match kind {
        UOI_FLAGS => VISIBLE.to_vec(),
        UOI_NAME => utf16_bytes("WinSta0\0"),
        UOI_TYPE => utf16_bytes("WindowStation\0"),
        _ => return Reply::unsupported(to_object(json!({ "information_class": kind }))),
    };
    let size = info.len() as u64;
    write_u32_if_set(uc, needed, size)?;
    if length < size {
        return set_error(uc, ERROR_INSUFFICIENT_BUFFER, 0);
    }
    uc.mem_write(output, &info)?;
    return Reply::status(1);
}

fn read_text(uc: &Engine, address: u64, wide: bool) -> Result<String> {
    if address == 0 {
        return Ok(String::new());
    }
    let units = if wide {
        text::units(&read_units(uc, address, 2, TEXT_LIMIT)?)
    } else {
        let bytes = read_units(uc, address, 1, TEXT_LIMIT)?;
        CodePage::Ansi.decode(&bytes, false).unwrap_or_default()
    };
    return Ok(String::from_utf16_lossy(&units));
}

/// Nobody can read the message, so it goes to the trace: it often says why
/// the program is about to end.
fn message_box(uc: &mut Engine, args: Arguments, wide: bool) -> Result<Reply> {
    let kind = args.dword(3);
    let text = read_text(uc, args[1], wide)?;
    let details = json!({
        "dialog_text": text,
        "dialog_title": read_text(uc, args[2], wide)?,
        "dialog_type": kind,
    });
    uc.data_mut().process.dialog_text = Some(text);
    let answer = ANSWERS.get((kind & TYPE_MASK) as usize);
    return Reply::value(answer.copied().unwrap_or(0), to_object(details));
}

/// The calls VMProtect makes to show an error message.
pub fn handler(symbol: &str) -> Option<Handler> {
    return match symbol {
        "getprocesswindowstation" => entry(|_, _, _| Reply::status(WINDOW_STATION), 0),
        "getuserobjectinformationw" => entry(get_user_object_information, 5),
        "messageboxa" => entry(|uc, _, args| message_box(uc, args, false), 4),
        "messageboxw" => entry(|uc, _, args| message_box(uc, args, true), 4),
        _ => None,
    };
}

#[cfg(test)]
mod tests {
    use x86rc_emu::Register;

    use super::*;
    use crate::arch::{Arch, BIT32, BIT64};
    use crate::guest::read_u32;
    use crate::report::EventKind;
    use crate::testing::{call, engine, place};
    use crate::tracer::read_register;
    use crate::tracer::testing::{add_import, process, run, DATA, LEAVE, MODES, OUTSIDE};

    const PLATFORMS: [&Arch; 2] = [&BIT64, &BIT32];

    #[test]
    fn the_window_station_describes_itself_as_windows_does() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            let station = call(&mut uc, "getprocesswindowstation", &[]).unwrap();
            for (kind, info) in [
                (UOI_FLAGS, VISIBLE.to_vec()),
                (UOI_NAME, utf16_bytes("WinSta0\0")),
                (UOI_TYPE, utf16_bytes("WindowStation\0")),
            ] {
                let output = place(&mut uc, &[0xCC; 32]);
                let needed = place(&mut uc, &[0xCC; 4]);
                let size = info.len() as u64;
                let query = |uc: &mut Engine, length: u64| {
                    let arguments = [station, kind, output, length, needed];
                    let result = call(uc, "getuserobjectinformationw", &arguments);
                    assert_eq!(read_u32(uc, needed).unwrap(), size);
                    return (result, uc.mem_read_as_vec(output, 32).unwrap());
                };
                assert_eq!(query(&mut uc, size - 1), (Some(0), vec![0xCC; 32]));
                assert_eq!(uc.data().process.last_error, ERROR_INSUFFICIENT_BUFFER);
                let mut filled = info.clone();
                filled.resize(32, 0xCC);
                assert_eq!(query(&mut uc, size), (Some(1), filled));
            }
            let other = [station + 4, UOI_FLAGS, 0, 0, 0];
            let result = call(&mut uc, "getuserobjectinformationw", &other);
            assert_eq!(result, Some(0));
            assert_eq!(uc.data().process.last_error, ERROR_INVALID_HANDLE);
        }
    }

    #[test]
    fn the_answer_is_a_button_of_the_message_box() {
        let mut uc = engine(&BIT64);
        let text = place(&mut uc, &utf16_bytes("text\0"));
        for (kind, answer) in [(0x10, 1), (0x31, 1), (0x34, 6), (0x15, 2), (0x7, 0)] {
            let arguments = [0, text, 0, kind];
            assert_eq!(call(&mut uc, "messageboxw", &arguments), Some(answer));
        }
    }

    #[test]
    fn the_message_ends_up_in_the_event() {
        #[rustfmt::skip]
        let show = [
            0x6A, 0x10, // push MB_ICONERROR
            0x6A, 0x00, // push 0
            0x68, 0x00, 0x10, 0x40, 0x00, // push DATA
            0x6A, 0x00, // push 0
            0xB8, 0x00, 0x08, 0x50, 0x00, // mov eax, OUTSIDE + 800h
            0xFF, 0xD0, // call eax
        ];
        for (name, message) in [
            ("MessageBoxA", b"caf\xE9 not found\0".to_vec()),
            ("MessageBoxW", utf16_bytes("café not found\0")),
        ] {
            for mode in MODES {
                let mut uc = process(&BIT32, &[&show[..], &LEAVE].concat());
                uc.mem_write(DATA, &message).unwrap();
                add_import(&mut uc, OUTSIDE + 0x800, "user32.dll", name);
                let stack = read_register(&uc, Register::Esp);
                assert_eq!(run(&mut uc, mode), (EventKind::ModuleExit, OUTSIDE));
                assert_eq!(read_register(&uc, Register::Esp), stack);
                let event = &uc.data().trace.events[0];
                assert_eq!(event.kind, EventKind::ImportStub);
                assert_eq!(event.details["dialog_text"], "café not found");
                // And in what the tool says about the end of the program.
                let reason = uc.data().stop_reason().unwrap().describe();
                assert!(reason.ends_with("dialog text café not found"), "{}", reason);
            }
        }
    }
}
