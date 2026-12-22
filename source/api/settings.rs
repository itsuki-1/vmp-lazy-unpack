use std::cmp::Ordering;

use crate::api::common::set_error;
use crate::api::startup::{encode, is_standard_handle};
use crate::api::text::OEM_CODE_PAGE;
use crate::api::{entry, writable_range, Arguments, Call, Handler, Reply};
use crate::error::Result;
use crate::guest::{read_uint, write_u32_if_set, write_uint};
use crate::tracer::Engine;
use crate::windows::basename;
use crate::windows::constants::{
    ERROR_BAD_ARGUMENTS, ERROR_INVALID_HANDLE, ERROR_NOACCESS, ERROR_OLD_WIN_VERSION,
};

pub const WINDOWS_DIRECTORY: &str = "C:\\Windows";
const SYSTEM_DIRECTORY: &str = "C:\\Windows\\system32";
const TEMPORARY_DIRECTORY: &str = "C:\\Users\\user\\AppData\\Local\\Temp\\";

const NORMAL_PRIORITY_CLASS: u64 = 0x20;
/// Set in every version condition mask.
const VALID_MASK: u64 = 1 << 63;
/// Processed input and output, with line input and echo.
const CONSOLE_MODE: u64 = 7;

/// Fills `buffer` with bytes that look random and are the same in every run.
fn random_bytes(uc: &mut Engine, buffer: u64, size: u64) -> Result<bool> {
    if !writable_range(uc, buffer, size) {
        return Ok(false);
    }
    let mut state = 0x9E37_79B9_7F4A_7C15 ^ uc.data().trace.blocks;
    let bytes: Vec<u8> = (0..size)
        .map(|_| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            return (state >> 32) as u8;
        })
        .collect();
    uc.mem_write(buffer, &bytes)?;
    return Ok(true);
}

fn random(uc: &mut Engine, buffer: u64, size: u64) -> Result<Reply> {
    if size != 0 && !random_bytes(uc, buffer, size)? {
        return set_error(uc, ERROR_NOACCESS, 0);
    }
    return Reply::status(1);
}

/// Answers a call for a directory, which returns the length of the text, or
/// the space needed when the buffer is too small.
fn directory(uc: &mut Engine, path: &str, buffer: u64, capacity: u64, wide: bool) -> Result<Reply> {
    let encoded = encode(&format!("{}\0", path), wide);
    let needed = encoded.len() as u64 / if wide { 2 } else { 1 };
    if capacity < needed {
        return Reply::status(needed);
    }
    uc.mem_write(buffer, &encoded)?;
    return Reply::status(needed - 1);
}

/// Programs start in their own folder, as the start parameters say too.
fn current_directory(uc: &mut Engine, args: Arguments, wide: bool) -> Result<Reply> {
    let path = uc.data().process.module_paths.get(&0).cloned();
    let path = path.unwrap_or_default();
    let mut folder = &path[..path.len() - basename(&path).len()];
    // Only the root of a drive keeps its separator.
    if folder.len() > "C:\\".len() {
        folder = &folder[..folder.len() - 1];
    }
    return directory(uc, folder, args[1], args.dword(0), wide);
}

/// Returns the mode before. The flag for alignment faults stays once it is set.
fn set_error_mode(uc: &mut Engine, _call: &Call, args: Arguments) -> Result<Reply> {
    const NO_ALIGNMENT_FAULTS: u64 = 4;
    let mode = &mut uc.data_mut().process.runtime.error_mode;
    let previous = *mode;
    *mode = args.dword(0) | previous & NO_ALIGNMENT_FAULTS;
    return Reply::status(previous);
}

fn get_console_mode(uc: &mut Engine, _call: &Call, args: Arguments) -> Result<Reply> {
    if !is_standard_handle(uc, args[0]) {
        return set_error(uc, ERROR_INVALID_HANDLE, 0);
    }
    write_u32_if_set(uc, args[1], CONSOLE_MODE)?;
    return Reply::status(1);
}

fn set_condition_mask(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    // The mask holds three bits for each part of the version. It takes two
    // arguments in 32-bit code.
    let (mask, kind, condition) = if call.arch.bits == 64 {
        (args[0], args.dword(1), args[2])
    } else {
        (args[0] | args[1] << 32, args.dword(2), args[3])
    };
    // Of several parts the last one counts.
    let Some(part) = (kind & 0xFF).checked_ilog2() else {
        return Reply::status(0);
    };
    let mask = mask | (condition & 7) << (3 * part) | VALID_MASK;
    if call.arch.bits == 32 {
        uc.reg_write(call.arch.dx, mask >> 32)?;
    }
    return Reply::status(mask & call.arch.mask);
}

/// Whether `order`, which is how this system compares to what was asked for,
/// is the one a condition wants.
fn satisfies(condition: u64, order: Ordering) -> bool {
    return match condition {
        1 => order.is_eq(),
        2 => order.is_gt(),
        3 => order.is_ge(),
        4 => order.is_lt(),
        5 => order.is_le(),
        _ => false,
    };
}

fn verify_version_info(uc: &mut Engine, call: &Call, args: Arguments, wide: bool) -> Result<Reply> {
    const ALL: u64 = 6;
    const ANY: u64 = 7;

    let (info, kind) = (args[0], args.dword(1));
    let mask = if call.arch.bits == 64 {
        args[2]
    } else {
        args[2] | args[3] << 32
    };
    let version = uc.data().catalog.windows;
    let extended = if wide { 276 } else { 148 };
    let asked = |part: u64, offset: u64, size: usize| -> Result<Option<u64>> {
        if kind & 1 << part == 0 {
            return Ok(None);
        }
        return Ok(Some(read_uint(uc, info + offset, size)?));
    };
    let condition = |part: u64| mask >> (3 * part) & 7;

    let suite = asked(6, extended + 4, 2)?.unwrap_or(0);
    if kind == 0 || (suite != 0 && !matches!(condition(6), ALL | ANY)) {
        return set_error(uc, ERROR_BAD_ARGUMENTS, 0);
    }
    let common = u64::from(version.suite_mask) & suite;
    let mut holds = suite == 0 || common == suite || (common != 0 && condition(6) == ANY);
    for (part, ours, offset, size) in [
        (2, version.build, 12, 4),
        (3, version.platform_id, 16, 4),
        (7, version.product_type, extended + 6, 1),
    ] {
        if let Some(wanted) = asked(part, offset, size)? {
            holds &= satisfies(condition(part), u64::from(ours).cmp(&wanted));
        }
    }
    // The parts of the version are one number, which the condition of the first
    // is for. Whatever that is, the same version satisfies it.
    let (mut order, mut first) = (Ordering::Equal, None);
    for (part, ours, offset, size) in [
        (1, version.major, 4, 4),
        (0, version.minor, 8, 4),
        (5, version.service_pack_major, extended, 2),
        (4, version.service_pack_minor, extended + 2, 2),
    ] {
        if let Some(wanted) = asked(part, offset, size)? {
            order = order.then(u64::from(ours).cmp(&wanted));
            first.get_or_insert(part);
        }
    }
    holds &= order.is_eq() || first.is_some_and(|part| satisfies(condition(part), order));
    if !holds {
        return set_error(uc, ERROR_OLD_WIN_VERSION, 0);
    }
    return Reply::status(1);
}

/// Settings of the process and the console, none of which change what the
/// model does, and a few questions about its surroundings.
pub fn handler(symbol: &str) -> Option<Handler> {
    return match symbol {
        "arefileapisansi" => entry(|_, _, _| Reply::status(1), 0),
        "setdefaultdlldirectories"
        | "setdlldirectorya"
        | "setdlldirectoryw"
        | "setcurrentdirectorya"
        | "setcurrentdirectoryw"
        | "setprocessdeppolicy"
        | "setthreadlocale"
        | "setconsolecp"
        | "setconsoleoutputcp"
        | "setconsoletitlea"
        | "setconsoletitlew" => entry(|_, _, _| Reply::status(1), 1),
        "setconsolemode"
        | "setconsolectrlhandler"
        | "setpriorityclass"
        | "setthreadpriority"
        | "setthreaderrormode"
        | "setthreaddescription" => entry(|_, _, _| Reply::status(1), 2),
        "setthreadpreferreduilanguages" | "setprocesspreferreduilanguages" => {
            entry(|_, _, _| Reply::status(1), 3)
        }
        "seterrormode" => entry(set_error_mode, 1),
        "geterrormode" => entry(
            |uc, _, _| Reply::status(uc.data().process.runtime.error_mode),
            0,
        ),
        "getthreadpriority" => entry(|_, _, _| Reply::status(0), 1),
        "getpriorityclass" => entry(|_, _, _| Reply::status(NORMAL_PRIORITY_CLASS), 1),
        "getconsolecp" | "getconsoleoutputcp" => entry(|_, _, _| Reply::status(OEM_CODE_PAGE), 0),
        "getconsolemode" => entry(get_console_mode, 2),
        "getwindowsdirectorya" | "getsystemwindowsdirectorya" => entry(
            |uc, _, args| directory(uc, WINDOWS_DIRECTORY, args[0], args.dword(1), false),
            2,
        ),
        "getwindowsdirectoryw" | "getsystemwindowsdirectoryw" => entry(
            |uc, _, args| directory(uc, WINDOWS_DIRECTORY, args[0], args.dword(1), true),
            2,
        ),
        "getsystemdirectorya" => entry(
            |uc, _, args| directory(uc, SYSTEM_DIRECTORY, args[0], args.dword(1), false),
            2,
        ),
        "getsystemdirectoryw" => entry(
            |uc, _, args| directory(uc, SYSTEM_DIRECTORY, args[0], args.dword(1), true),
            2,
        ),
        "getcurrentdirectorya" => entry(|uc, _, args| current_directory(uc, args, false), 2),
        "getcurrentdirectoryw" => entry(|uc, _, args| current_directory(uc, args, true), 2),
        "gettemppatha" | "gettemppath2a" => entry(
            |uc, _, args| directory(uc, TEMPORARY_DIRECTORY, args[1], args.dword(0), false),
            2,
        ),
        "gettemppathw" | "gettemppath2w" => entry(
            |uc, _, args| directory(uc, TEMPORARY_DIRECTORY, args[1], args.dword(0), true),
            2,
        ),
        "processprng" => entry(|uc, _, args| random(uc, args[0], args[1]), 2),
        // RtlGenRandom
        "systemfunction036" => entry(|uc, _, args| random(uc, args[0], args.dword(1)), 2),
        "bcryptgenrandom" => entry(
            |uc, _, args| {
                random(uc, args[1], args.dword(2))?;
                return Reply::status(0);
            },
            4,
        ),
        "versetconditionmask" => entry(set_condition_mask, 4),
        "verifyversioninfoa" => entry(
            |uc, call, args| verify_version_info(uc, call, args, false),
            4,
        ),
        "verifyversioninfow" => entry(
            |uc, call, args| verify_version_info(uc, call, args, true),
            4,
        ),
        "eventregister" => entry(
            |uc, _, args| {
                write_uint(uc, args[3], 0, 8)?;
                return Reply::status(0);
            },
            4,
        ),
        _ => None,
    };
}

#[cfg(test)]
mod tests {
    use crate::api::common::put;
    use crate::arch::{Arch, BIT32, BIT64};
    use crate::guest::{read_utf16, utf16_bytes};
    use crate::testing::{call, engine, place};
    use x86rc_emu::Register;

    const PLATFORMS: [&Arch; 2] = [&BIT64, &BIT32];

    #[test]
    fn directories_ask_for_enough_space() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            let paths = &mut uc.data_mut().process.module_paths;
            paths.insert(0, "C:\\Users\\user\\app.exe".to_string());
            let output = place(&mut uc, &[0xCC; 64]);
            assert_eq!(
                call(&mut uc, "getwindowsdirectoryw", &[output, 10]),
                Some(11)
            );
            assert_eq!(
                call(&mut uc, "getwindowsdirectoryw", &[output, 11]),
                Some(10)
            );
            let text = uc.mem_read_as_vec(output, 23).unwrap();
            assert_eq!(text[..20], utf16_bytes("C:\\Windows")[..]);
            assert_eq!(text[20..], [0, 0, 0xCC]);
            // the buffer comes second here
            assert_eq!(
                call(&mut uc, "getcurrentdirectorya", &[32, output]),
                Some(13)
            );
            assert_eq!(
                uc.mem_read_as_vec(output, 14).unwrap(),
                b"C:\\Users\\user\0"
            );
        }
    }

    /// The start parameters name the folder of the program as well.
    #[test]
    fn a_program_starts_in_its_own_folder() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            for (path, folder) in [
                ("C:\\my files\\Café\\app.exe", "C:\\my files\\Café"),
                ("C:\\host.exe", "C:\\"),
            ] {
                let paths = &mut uc.data_mut().process.module_paths;
                paths.insert(0, path.to_string());
                let output = place(&mut uc, &[0xCC; 64]);
                let length = folder.chars().count() as u64;
                let get = [length, output];
                let needed = call(&mut uc, "getcurrentdirectoryw", &get);
                assert_eq!(needed, Some(length + 1));
                let get = [length + 1, output];
                let written = call(&mut uc, "getcurrentdirectoryw", &get);
                assert_eq!(written, Some(length));
                assert_eq!(read_utf16(&uc, output).unwrap(), folder);
                let written = call(&mut uc, "getcurrentdirectorya", &get);
                assert_eq!(written, Some(length));
            }
        }
    }

    #[test]
    fn random_bytes_fill_the_buffer_and_nothing_else() {
        let mut uc = engine(&BIT64);
        let output = place(&mut uc, &[0; 40]);
        assert_eq!(call(&mut uc, "processprng", &[output, 32]), Some(1));
        let bytes = uc.mem_read_as_vec(output, 40).unwrap();
        assert!(bytes[..32].iter().filter(|byte| **byte != 0).count() > 24);
        assert_eq!(bytes[32..], [0; 8]);
        assert_eq!(call(&mut uc, "systemfunction036", &[0x10, 32]), Some(0));
    }

    #[test]
    fn version_masks_are_built_like_windows_does() {
        // major and minor version, greater or equal
        let mut uc = engine(&BIT64);
        let mask = call(&mut uc, "versetconditionmask", &[0, 2, 3, 0]).unwrap();
        assert_eq!(mask, 0x8000_0000_0000_0018);
        let both = call(&mut uc, "versetconditionmask", &[mask, 1, 3, 0]);
        assert_eq!(both, Some(0x8000_0000_0000_001B));
        assert_eq!(call(&mut uc, "versetconditionmask", &[0, 3, 3, 0]), Some(mask));
        let mut uc = engine(&BIT32);
        let mask = call(&mut uc, "versetconditionmask", &[0x1B, 0, 0x20, 3]);
        assert_eq!(mask, Some(0x1801B));
        assert_eq!(uc.reg_read(Register::Edx).unwrap(), 0x8000_0000);
    }

    /// The answers are those of Windows 11 for the same questions.
    #[test]
    fn versions_are_compared_like_windows_does() {
        const MINOR: u64 = 0;
        const MAJOR: u64 = 1;
        const BUILD: u64 = 2;
        const PRODUCT: u64 = 7;
        const EQUAL: u64 = 1;
        const GREATER: u64 = 2;
        const AT_LEAST: u64 = 3;
        const LESS: u64 = 4;
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            for (parts, [major, minor, build, product], error) in [
                (&[(MAJOR, AT_LEAST), (MINOR, AT_LEAST)][..], [6, 1, 0, 0], 0),
                (&[(MAJOR, AT_LEAST), (MINOR, AT_LEAST)], [10, 1, 0, 0], 1150),
                (&[(MAJOR, AT_LEAST), (MINOR, AT_LEAST)], [11, 0, 0, 0], 1150),
                (&[(MAJOR, EQUAL), (MINOR, EQUAL)], [5, 1, 0, 0], 1150),
                (&[(MAJOR, EQUAL), (MINOR, EQUAL)], [10, 0, 0, 0], 0),
                (&[(MAJOR, LESS)], [6, 0, 0, 0], 1150),
                (&[(MAJOR, LESS)], [11, 0, 0, 0], 0),
                (&[(MAJOR, GREATER)], [10, 0, 0, 0], 0),
                (&[(BUILD, GREATER)], [0, 0, 26200, 0], 1150),
                (&[(BUILD, AT_LEAST)], [0, 0, 26200, 0], 0),
                (
                    &[(MAJOR, EQUAL), (BUILD, AT_LEAST)],
                    [10, 0, 30000, 0],
                    1150,
                ),
                (&[(PRODUCT, EQUAL)], [0, 0, 0, 1], 0),
                (&[(PRODUCT, EQUAL)], [0, 0, 0, 3], 1150),
                (&[], [10, 0, 0, 0], 160),
            ] {
                let mut info = vec![0u8; 284];
                for (offset, value, size) in [
                    (4, major, 4),
                    (8, minor, 4),
                    (12, build, 4),
                    (282, product, 1),
                ] {
                    put(&mut info, offset, value, size);
                }
                let info = place(&mut uc, &info);
                let (mut kind, mut mask) = (0, 0u64);
                for (part, condition) in parts {
                    kind |= 1 << part;
                    mask |= condition << (3 * part) | 1 << 63;
                }
                let arguments = if arch.bits == 64 {
                    [info, kind, mask, 0]
                } else {
                    [info, kind, mask & 0xFFFF_FFFF, mask >> 32]
                };
                uc.data_mut().process.last_error = 0;
                let result = call(&mut uc, "verifyversioninfow", &arguments);
                let answer = (result, uc.data().process.last_error);
                let expected = (Some(u64::from(error == 0)), error);
                assert_eq!(answer, expected, "{:?} {} {}", parts, major, minor);
            }
        }
    }

    /// The answers are those of Windows 11 for the same modes.
    #[test]
    fn the_error_mode_is_remembered() {
        let mut uc = engine(&BIT64);
        for (mode, previous) in [(0x400, 0), (1, 0x400), (0x8007, 1), (0, 0x8007), (0, 4)] {
            assert_eq!(call(&mut uc, "seterrormode", &[mode]), Some(previous));
        }
        assert_eq!(call(&mut uc, "geterrormode", &[]), Some(4));
    }

    #[test]
    fn only_a_console_has_a_mode() {
        let mut uc = engine(&BIT32);
        let console = call(&mut uc, "getstdhandle", &[0xFFFF_FFF5]).unwrap();
        let output = place(&mut uc, &[0; 4]);
        assert_eq!(call(&mut uc, "getconsolemode", &[console, output]), Some(1));
        assert_eq!(call(&mut uc, "getconsolemode", &[0x1234, output]), Some(0));
    }
}
