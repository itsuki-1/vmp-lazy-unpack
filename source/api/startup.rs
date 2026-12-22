use std::collections::HashMap;

use serde_json::json;

use crate::api::common::{module_at, module_handle, put, put_ptr, set_error};
use crate::api::text::{self, CodePage};
use crate::api::{entry, Arguments, Call, Handler, Reply, Target};
use crate::error::Result;
use crate::guest::{
    read_ptr, read_uint, read_units, read_utf16, utf16_bytes, write_ptr, write_ptr_if_set,
    write_u32_if_set, write_u64_if_set, write_uint,
};
use crate::report::to_object;
use crate::tracer::{heap_allocate, Engine};
use crate::windows::constants::{
    ERROR_ENVVAR_NOT_FOUND, ERROR_INSUFFICIENT_BUFFER, ERROR_INVALID_FLAGS, ERROR_INVALID_HANDLE,
    ERROR_INVALID_PARAMETER, ERROR_NO_UNICODE_TRANSLATION,
};
use crate::windows::files::Handle;
use crate::windows::{KUSER_SHARED_DATA_BASE, PAGE_SIZE, REGION_ALIGNMENT};

const TICK_COUNT: u64 = 0x1234_5678;
const SYSTEM_TIME: u64 = 0x01D9_0000_0000_0000;
/// The clock counts 100 ns units, the rate of the performance counter and of
/// file times.
const CLOCK_FREQUENCY: u64 = 10_000_000;
const CLOCK_PER_MILLISECOND: u64 = CLOCK_FREQUENCY / 1000;
const CLOCK_STEP: u64 = 10;
/// Milliseconds in a tick of the shared page, which has 24 binary places.
pub const TICK_MULTIPLIER: u64 = 0x0FA0_0000;
const CYCLES_PER_CLOCK: u64 = 300;
const INFINITE: u64 = 0xFFFF_FFFF;

/// Where a text without an end is cut off, like a wide one.
const TEXT_LIMIT: usize = 512;

const SLOT_LIMIT: usize = 1088;
const THREAD_BLOCK_SLOTS: u64 = 64;
const OUT_OF_INDEXES: u64 = 0xFFFF_FFFF;

const FILE_TYPE_UNKNOWN: u64 = 0;
const FILE_TYPE_DISK: u64 = 1;
const FILE_TYPE_CHAR: u64 = 2;
/// `STD_INPUT_HANDLE`, `STD_OUTPUT_HANDLE` and `STD_ERROR_HANDLE`.
pub const STANDARD_HANDLES: [(u64, u64); 3] = [
    (0xFFFF_FFF6, 0x50),
    (0xFFFF_FFF5, 0x54),
    (0xFFFF_FFF4, 0x58),
];

/// Double width compare exchange, the time stamp counter, no execute, the 128
/// bit compare exchange and fast fail. Vector instructions leave the emulator
/// one by one, which is slow, so the runtime is told that there are none.
const PROCESSOR_FEATURES: [u64; 5] = [2, 8, 12, 14, 23];

pub const LOCALE: u64 = 0x409;
const LOCALE_NAME: &str = "en-US";
const LOCALE_RETURN_NUMBER: u64 = 0x2000_0000;
const LOCALE_TYPE_MASK: u64 = 0xFFFF;
const LOCALE_STRINGS: [(u64, &str); 19] = [
    (0x0001, "0409"),
    (0x0002, "English (United States)"),
    (0x0003, "ENU"),
    (0x0004, "English"),
    (0x0005, "1"),
    (0x0006, "United States"),
    (0x0007, "USA"),
    (0x0009, "0409"),
    (0x000B, "437"),
    (0x000E, "."),
    (0x000F, ","),
    (0x0010, "3;0"),
    (0x0014, "$"),
    (0x0059, "en"),
    (0x005A, "US"),
    (0x005C, LOCALE_NAME),
    (0x1001, "English"),
    (0x1002, "United States"),
    (0x1004, "1252"),
];

const ENVIRONMENT: [(&str, &str); 16] = [
    ("ALLUSERSPROFILE", "C:\\ProgramData"),
    ("APPDATA", "C:\\Users\\user\\AppData\\Roaming"),
    ("COMPUTERNAME", "DESKTOP"),
    ("ComSpec", "C:\\Windows\\system32\\cmd.exe"),
    ("LOCALAPPDATA", "C:\\Users\\user\\AppData\\Local"),
    ("NUMBER_OF_PROCESSORS", "1"),
    ("OS", "Windows_NT"),
    ("Path", "C:\\Windows\\system32;C:\\Windows"),
    ("ProgramData", "C:\\ProgramData"),
    ("SystemDrive", "C:"),
    ("SystemRoot", "C:\\Windows"),
    ("TEMP", "C:\\Users\\user\\AppData\\Local\\Temp"),
    ("TMP", "C:\\Users\\user\\AppData\\Local\\Temp"),
    ("USERNAME", "user"),
    ("USERPROFILE", "C:\\Users\\user"),
    ("windir", "C:\\Windows"),
];

const MB_ERR_INVALID_CHARS: u64 = 8;
const LCMAP_LOWERCASE: u64 = 0x100;
const LCMAP_UPPERCASE: u64 = 0x200;
const LCMAP_SORTKEY: u64 = 0x400;
const CT_CTYPE1: u64 = 1;

/// What the calls below keep between calls.
#[derive(Default)]
pub struct Runtime {
    clock: u64,
    command_line: [Option<u64>; 2],
    thread_slots: Slots,
    fiber_slots: Slots,
    standard_handles: HashMap<u64, u64>,
    exception_filter: u64,
    pub error_mode: u64,
}

#[derive(Default)]
struct Slots(Vec<Option<u64>>);

impl Slots {
    fn allocate(&mut self) -> Option<u64> {
        let free = self.0.iter().position(Option::is_none);
        let index = free.unwrap_or(self.0.len());
        if index >= SLOT_LIMIT {
            return None;
        }
        if index == self.0.len() {
            self.0.push(None);
        }
        self.0[index] = Some(0);
        return Some(index as u64);
    }

    fn free(&mut self, index: u64) -> bool {
        return self
            .0
            .get_mut(index as usize)
            .is_some_and(|slot| slot.take().is_some());
    }

    fn get(&self, index: u64) -> Option<u64> {
        return self.0.get(index as usize).copied().flatten();
    }

    fn set(&mut self, index: u64, value: u64) -> bool {
        let slot = self.0.get_mut(index as usize).and_then(Option::as_mut);
        return slot.map(|slot| *slot = value).is_some();
    }
}

fn runtime(uc: &mut Engine) -> &mut Runtime {
    return &mut uc.data_mut().process.runtime;
}

/// Reading the clock moves it, so a loop waiting for time to pass ends.
fn read_clock(uc: &mut Engine, step: u64) -> u64 {
    let runtime = runtime(uc);
    runtime.clock = runtime.clock.saturating_add(step);
    return runtime.clock;
}

/// Lets `duration` pass on every clock the guest can read, the processor time
/// stamp included, so a check that sleeping takes time holds.
fn pass_time(uc: &mut Engine, duration: u64) {
    let runtime = runtime(uc);
    runtime.clock = runtime.clock.saturating_add(duration);
    let trace = &mut uc.data_mut().trace;
    trace.timestamp = trace
        .timestamp
        .saturating_add(duration.saturating_mul(CYCLES_PER_CLOCK));
}

fn tick_count(uc: &mut Engine) -> u64 {
    return TICK_COUNT + read_clock(uc, CLOCK_PER_MILLISECOND) / CLOCK_PER_MILLISECOND;
}

/// First and last byte of the clocks in the page all processes share: the time
/// since the start and the system time, and further on the ticks.
pub const SHARED_CLOCKS: [(u64, u64); 2] = [
    (KUSER_SHARED_DATA_BASE + 0x08, KUSER_SHARED_DATA_BASE + 0x1F),
    (
        KUSER_SHARED_DATA_BASE + 0x320,
        KUSER_SHARED_DATA_BASE + 0x32B,
    ),
];

/// Sets the clocks in the shared page before the guest reads one of them.
/// This moves them like a call does, so waiting for them ends as well.
pub fn update_shared_clocks(uc: &mut Engine) -> Result<()> {
    let milliseconds = tick_count(uc);
    let clock = runtime(uc).clock;
    for (offset, value) in [
        (0x08, TICK_COUNT * CLOCK_PER_MILLISECOND + clock),
        (0x14, SYSTEM_TIME + clock),
        (0x320, (milliseconds << 24) / TICK_MULTIPLIER),
    ] {
        // The high half comes twice, so that readers notice a change.
        write_uint(uc, KUSER_SHARED_DATA_BASE + offset, value, 8)?;
        write_uint(uc, KUSER_SHARED_DATA_BASE + offset + 8, value >> 32, 4)?;
    }
    return Ok(());
}

fn get_tick_count(uc: &mut Engine, _call: &Call, _: Arguments) -> Result<Reply> {
    let ticks = tick_count(uc);
    return Reply::status(ticks & 0xFFFF_FFFF);
}

fn get_tick_count64(uc: &mut Engine, call: &Call, _: Arguments) -> Result<Reply> {
    let ticks = tick_count(uc);
    if call.arch.ptr == 4 {
        uc.reg_write(call.arch.dx, ticks >> 32)?;
    }
    return Reply::status(ticks & call.arch.mask);
}

fn query_performance_counter(uc: &mut Engine, _call: &Call, args: Arguments) -> Result<Reply> {
    let counter = read_clock(uc, CLOCK_STEP);
    write_u64_if_set(uc, args[0], counter)?;
    return Reply::status(1);
}

fn get_system_time_as_file_time(uc: &mut Engine, _call: &Call, args: Arguments) -> Result<Reply> {
    let time = SYSTEM_TIME + read_clock(uc, CLOCK_STEP);
    write_u64_if_set(uc, args[0], time)?;
    return Reply::status(0);
}

/// Creation, exit, kernel and user time. The runtimes of Visual Studio 2010 to
/// 2013 and `concrt140` ask for them when they start.
fn get_thread_times(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    if call.handle_error(uc, args[0], Target::Thread).is_some() {
        return set_error(uc, ERROR_INVALID_HANDLE, 0);
    }
    let user = call.stack_slot(uc, 4)?;
    let spent = read_clock(uc, CLOCK_STEP);
    for (address, time) in [(args[1], SYSTEM_TIME), (args[2], 0), (args[3], 0), (user, spent)] {
        write_u64_if_set(uc, address, time)?;
    }
    return Reply::status(1);
}

fn sleep(uc: &mut Engine, _call: &Call, args: Arguments) -> Result<Reply> {
    let milliseconds = args.dword(0);
    let details = to_object(json!({ "milliseconds": milliseconds }));
    if milliseconds == INFINITE {
        return Reply::unsupported(details);
    }
    pass_time(uc, milliseconds * CLOCK_PER_MILLISECOND);
    return Reply::value(0, details);
}

fn nt_delay_execution(uc: &mut Engine, _call: &Call, args: Arguments) -> Result<Reply> {
    // Negative intervals are relative. Absolute ones name a time in the past
    // for this clock more often than not, so they do not wait.
    let interval = read_uint(uc, args[1], 8).map_or(0, |value| value as i64);
    if interval < 0 {
        pass_time(uc, interval.unsigned_abs());
    }
    return Reply::status(0);
}

pub fn guest_text(uc: &Engine, address: u64, wide: bool) -> Result<String> {
    if wide || address == 0 {
        return Ok(read_utf16(uc, address)?);
    }
    let bytes = read_units(uc, address, 1, TEXT_LIMIT)?;
    let units = CodePage::Ansi.decode(&bytes, false).unwrap_or_default();
    return Ok(String::from_utf16_lossy(&units));
}

fn guest_string(uc: &mut Engine, text: &str, wide: bool) -> Result<u64> {
    let mut encoded = encode(text, wide);
    encoded.extend_from_slice(&[0, 0]);
    let address = heap_allocate(uc, encoded.len() as u64)?;
    uc.mem_write(address, &encoded)?;
    return Ok(address);
}

pub fn encode(text: &str, wide: bool) -> Vec<u8> {
    if wide {
        return utf16_bytes(text);
    }
    let units: Vec<u16> = text.encode_utf16().collect();
    return CodePage::Ansi.encode(&units, b'?').0;
}

/// The command line of a program that was started without arguments.
pub fn command_line(path: &str) -> String {
    return format!("\"{}\"", path);
}

/// All environment variables, each with the zero that ends it.
pub fn environment_block() -> String {
    return ENVIRONMENT
        .iter()
        .map(|(name, value)| format!("{}={}\0", name, value))
        .collect();
}

fn get_command_line(uc: &mut Engine, wide: bool) -> Result<Reply> {
    if let Some(address) = runtime(uc).command_line[usize::from(wide)] {
        return Reply::status(address);
    }
    let path = uc.data().process.module_paths.get(&0).cloned();
    let line = command_line(&path.unwrap_or_default());
    let address = guest_string(uc, &line, wide)?;
    runtime(uc).command_line[usize::from(wide)] = Some(address);
    return Reply::value(address, to_object(json!({ "command_line": line })));
}

fn get_environment_strings(uc: &mut Engine, wide: bool) -> Result<Reply> {
    return Reply::status(guest_string(uc, &environment_block(), wide)?);
}

fn get_environment_variable(uc: &mut Engine, args: Arguments, wide: bool) -> Result<Reply> {
    let capacity = args.dword(2);
    let name = guest_text(uc, args[0], wide)?;
    let Some((_, value)) = ENVIRONMENT
        .iter()
        .find(|(known, _)| known.eq_ignore_ascii_case(&name))
    else {
        return set_error(uc, ERROR_ENVVAR_NOT_FOUND, 0);
    };
    let width = if wide { 2 } else { 1 };
    let mut encoded = encode(value, wide);
    let length = encoded.len() as u64 / width;
    if capacity <= length {
        return Reply::status(length + 1);
    }
    encoded.resize(encoded.len() + width as usize, 0);
    uc.mem_write(args[1], &encoded)?;
    return Reply::status(length);
}

fn get_startup_info(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let size = if call.arch.bits == 64 { 104 } else { 68 };
    let mut info = vec![0u8; size];
    put(&mut info, 0, size as u64, 4);
    uc.mem_write(args[0], &info)?;
    return Reply::status(0);
}

fn get_system_info(uc: &mut Engine, call: &Call, args: Arguments, native: bool) -> Result<Reply> {
    const INTEL: (u64, u64) = (0, 586);
    const AMD64: (u64, u64) = (9, 8664);
    let wow64 = call.arch.bits == 32 && native && uc.data().catalog.wow64().unwrap_or(false);
    let (architecture, processor) = if call.arch.bits == 64 || wow64 {
        AMD64
    } else {
        INTEL
    };
    let ptr = call.arch.ptr;
    let mask = uc.data().process.system_affinity_mask;
    let mut info = vec![0u8; (24 + 3 * ptr) as usize];
    put(&mut info, 0, architecture, 2);
    put(&mut info, 4, PAGE_SIZE, 4);
    put_ptr(call, &mut info, 8, REGION_ALIGNMENT);
    put_ptr(call, &mut info, 8 + ptr, call.arch.nt.maximum_user_address);
    put_ptr(call, &mut info, 8 + 2 * ptr, mask);
    put(&mut info, 8 + 3 * ptr, mask.count_ones().into(), 4);
    put(&mut info, 12 + 3 * ptr, processor, 4);
    put(&mut info, 16 + 3 * ptr, REGION_ALIGNMENT, 4);
    put(&mut info, 20 + 3 * ptr, 6, 2);
    uc.mem_write(args[0], &info)?;
    return Reply::status(0);
}

fn standard_handle(uc: &Engine, number: u64) -> Option<u64> {
    let known = STANDARD_HANDLES
        .iter()
        .find(|(known, _)| *known == number)
        .map(|(_, handle)| *handle)?;
    let replaced = &uc.data().process.runtime.standard_handles;
    return Some(replaced.get(&number).copied().unwrap_or(known));
}

pub fn is_standard_handle(uc: &Engine, handle: u64) -> bool {
    return STANDARD_HANDLES
        .iter()
        .any(|(number, _)| standard_handle(uc, *number) == Some(handle));
}

fn get_std_handle(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    return match standard_handle(uc, args.dword(0)) {
        Some(handle) => Reply::status(handle),
        None => set_error(uc, ERROR_INVALID_HANDLE, call.arch.mask),
    };
}

fn set_std_handle(uc: &mut Engine, _call: &Call, args: Arguments) -> Result<Reply> {
    let number = args.dword(0);
    if standard_handle(uc, number).is_none() {
        return set_error(uc, ERROR_INVALID_HANDLE, 0);
    }
    runtime(uc).standard_handles.insert(number, args[1]);
    return Reply::status(1);
}

fn get_file_type(uc: &mut Engine, _call: &Call, args: Arguments) -> Result<Reply> {
    if STANDARD_HANDLES
        .iter()
        .any(|(_, handle)| *handle == args[0])
    {
        return Reply::status(FILE_TYPE_CHAR);
    }
    if let Some(Handle::File(_)) = uc.data().process.files.handles.get(&args[0]) {
        return Reply::status(FILE_TYPE_DISK);
    }
    return set_error(uc, ERROR_INVALID_HANDLE, FILE_TYPE_UNKNOWN);
}

fn set_unhandled_exception_filter(uc: &mut Engine, _call: &Call, args: Arguments) -> Result<Reply> {
    let previous = std::mem::replace(&mut runtime(uc).exception_filter, args[0]);
    return Reply::status(previous);
}

fn slots(uc: &mut Engine, fiber: bool) -> &mut Slots {
    let runtime = runtime(uc);
    return if fiber {
        &mut runtime.fiber_slots
    } else {
        &mut runtime.thread_slots
    };
}

/// Address of a slot in the thread block, which holds the first ones. Programs
/// can use them there without a call.
fn slot_address(uc: &Engine, index: u64, fiber: bool) -> Option<u64> {
    let arch = uc.data().arch;
    let first = if arch.bits == 64 { 0x1480 } else { 0xE10 };
    let inside = !fiber && index < THREAD_BLOCK_SLOTS;
    return inside.then(|| arch.teb_base + first + index * arch.ptr);
}

fn store_slot(uc: &mut Engine, index: u64, value: u64, fiber: bool) {
    if let Some(address) = slot_address(uc, index, fiber) {
        // Not every process of a test has a thread block.
        let _ = write_ptr(uc, uc.data().arch, address, value);
    }
}

fn allocate_slot(uc: &mut Engine, fiber: bool) -> Result<Reply> {
    let Some(index) = slots(uc, fiber).allocate() else {
        return Reply::status(OUT_OF_INDEXES);
    };
    store_slot(uc, index, 0, fiber);
    return Reply::status(index);
}

fn free_slot(uc: &mut Engine, args: Arguments, fiber: bool) -> Result<Reply> {
    if slots(uc, fiber).free(args.dword(0)) {
        return Reply::status(1);
    }
    return set_error(uc, ERROR_INVALID_PARAMETER, 0);
}

fn slot_value(uc: &mut Engine, args: Arguments, fiber: bool) -> Result<Reply> {
    let index = args.dword(0);
    let Some(mut value) = slots(uc, fiber).get(index) else {
        return set_error(uc, ERROR_INVALID_PARAMETER, 0);
    };
    if let Some(address) = slot_address(uc, index, fiber) {
        value = read_ptr(uc, uc.data().arch, address).unwrap_or(value);
    }
    return set_error(uc, 0, value);
}

fn set_slot_value(uc: &mut Engine, args: Arguments, fiber: bool) -> Result<Reply> {
    let (index, value) = (args.dword(0), args[1]);
    if !slots(uc, fiber).set(index, value) {
        return set_error(uc, ERROR_INVALID_PARAMETER, 0);
    }
    store_slot(uc, index, value, fiber);
    return Reply::status(1);
}

fn interlocked(
    uc: &mut Engine,
    args: Arguments,
    update: impl FnOnce(u32) -> u32,
) -> Result<(u64, u64)> {
    let old = read_uint(uc, args[0], 4)?;
    let new = u64::from(update(old as u32));
    write_uint(uc, args[0], new, 4)?;
    return Ok((old, new));
}

fn get_cp_info(uc: &mut Engine, _call: &Call, args: Arguments) -> Result<Reply> {
    let Some(page) = CodePage::from_number(args.dword(0)) else {
        return set_error(uc, ERROR_INVALID_PARAMETER, 0);
    };
    let mut info = [0u8; 18];
    put(&mut info, 0, page.maximum_length(), 4);
    info[4] = b'?';
    uc.mem_write(args[1], &info)?;
    return Reply::status(1);
}

/// Reads a string argument whose count is -1 when it is zero terminated. The
/// terminator is part of the string then, as it is for Windows.
fn counted_units(uc: &Engine, address: u64, count: u64, width: usize) -> Result<Vec<u8>> {
    if count as u32 as i32 >= 0 {
        return Ok(uc.mem_read_as_vec(address, count as usize * width)?);
    }
    let mut bytes = read_units(uc, address, width, usize::MAX)?;
    bytes.resize(bytes.len() + width, 0);
    return Ok(bytes);
}

fn wide_units(uc: &Engine, address: u64, count: u64) -> Result<Vec<u16>> {
    let bytes = counted_units(uc, address, count, 2)?;
    return Ok(text::units(&bytes));
}

/// Answers a call that copies into a buffer of `capacity` units: without a
/// buffer it returns the size needed, and one that is too small fails.
fn fill(uc: &mut Engine, output: u64, capacity: u64, data: &[u8], width: u64) -> Result<Reply> {
    let count = data.len() as u64 / width;
    if capacity == 0 {
        return Reply::status(count);
    }
    if capacity < count {
        return set_error(uc, ERROR_INSUFFICIENT_BUFFER, 0);
    }
    uc.mem_write(output, data)?;
    return Reply::status(count);
}

fn multi_byte_to_wide_char(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let (page, flags, source, count) = (args.dword(0), args.dword(1), args[2], args.dword(3));
    let output = call.stack_slot(uc, 4)?;
    let capacity = call.stack_dword(uc, 5)?;
    let Some(page) = CodePage::from_number(page).filter(|_| count != 0) else {
        return set_error(uc, ERROR_INVALID_PARAMETER, 0);
    };
    let bytes = counted_units(uc, source, count, 1)?;
    let Some(units) = page.decode(&bytes, flags & MB_ERR_INVALID_CHARS != 0) else {
        return set_error(uc, ERROR_NO_UNICODE_TRANSLATION, 0);
    };
    return fill(uc, output, capacity, &text::bytes(&units), 2);
}

fn wide_char_to_multi_byte(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let (page, source, count) = (args.dword(0), args[2], args.dword(3));
    let output = call.stack_slot(uc, 4)?;
    let capacity = call.stack_dword(uc, 5)?;
    let default = call.stack_slot(uc, 6)?;
    let used_default = call.stack_slot(uc, 7)?;
    let Some(page) = CodePage::from_number(page).filter(|_| count != 0) else {
        return set_error(uc, ERROR_INVALID_PARAMETER, 0);
    };
    let units = wide_units(uc, source, count)?;
    let default = if default == 0 {
        b'?'
    } else {
        read_uint(uc, default, 1)? as u8
    };
    let (bytes, replaced) = page.encode(&units, default);
    write_u32_if_set(uc, used_default, u64::from(replaced))?;
    return fill(uc, output, capacity, &bytes, 1);
}

fn write_character_types(uc: &mut Engine, kind: u64, units: &[u16], output: u64) -> Result<Reply> {
    if kind != CT_CTYPE1 {
        return Reply::unsupported(to_object(json!({ "character_type": kind })));
    }
    let types: Vec<u16> = units
        .iter()
        .map(|unit| text::character_type(*unit))
        .collect();
    uc.mem_write(output, &text::bytes(&types))?;
    return Reply::status(1);
}

fn get_string_type_w(uc: &mut Engine, _call: &Call, args: Arguments) -> Result<Reply> {
    let units = wide_units(uc, args[1], args.dword(2))?;
    return write_character_types(uc, args.dword(0), &units, args[3]);
}

fn get_string_type_ex(uc: &mut Engine, call: &Call, args: Arguments, wide: bool) -> Result<Reply> {
    let (kind, source, count) = (args.dword(1), args[2], args.dword(3));
    let output = call.stack_slot(uc, 4)?;
    let units = if wide {
        wide_units(uc, source, count)?
    } else {
        let bytes = counted_units(uc, source, count, 1)?;
        CodePage::Ansi.decode(&bytes, false).unwrap_or_default()
    };
    return write_character_types(uc, kind, &units, output);
}

fn map_string(uc: &mut Engine, call: &Call, args: Arguments, wide: bool) -> Result<Reply> {
    let (flags, source, count) = (args.dword(1), args[2], args.dword(3));
    let output = call.stack_slot(uc, 4)?;
    let capacity = call.stack_dword(uc, 5)?;
    if flags & LCMAP_SORTKEY != 0 {
        return Reply::unsupported(to_object(json!({ "map_flags": flags })));
    }
    if count == 0 {
        return set_error(uc, ERROR_INVALID_PARAMETER, 0);
    }
    let mapped = |units: Vec<u16>| -> Vec<u16> {
        return units
            .into_iter()
            .map(|unit| match flags & (LCMAP_LOWERCASE | LCMAP_UPPERCASE) {
                LCMAP_LOWERCASE => text::lowercase(unit),
                LCMAP_UPPERCASE => text::uppercase(unit),
                _ => unit,
            })
            .collect();
    };
    if wide {
        let units = mapped(wide_units(uc, source, count)?);
        return fill(uc, output, capacity, &text::bytes(&units), 2);
    }
    let bytes = counted_units(uc, source, count, 1)?;
    let units = mapped(CodePage::Ansi.decode(&bytes, false).unwrap_or_default());
    return fill(
        uc,
        output,
        capacity,
        &CodePage::Ansi.encode(&units, b'?').0,
        1,
    );
}

fn get_locale_info(uc: &mut Engine, args: Arguments, wide: bool) -> Result<Reply> {
    let (requested, output, capacity) = (args.dword(1), args[2], args.dword(3));
    let kind = requested & LOCALE_TYPE_MASK;
    let Some((_, value)) = LOCALE_STRINGS.iter().find(|(known, _)| *known == kind) else {
        return set_error(uc, ERROR_INVALID_FLAGS, 0);
    };
    let width = if wide { 2 } else { 1 };
    if requested & LOCALE_RETURN_NUMBER == 0 {
        return fill(
            uc,
            output,
            capacity,
            &encode(&format!("{}\0", value), wide),
            width,
        );
    }
    let radix = if value.len() == 4 && value.starts_with('0') {
        16
    } else {
        10
    };
    return match u32::from_str_radix(value, radix) {
        Ok(number) => fill(uc, output, capacity, &number.to_le_bytes(), width),
        Err(_) => set_error(uc, ERROR_INVALID_FLAGS, 0),
    };
}

fn get_module_handle_ex(
    uc: &mut Engine,
    call: &Call,
    args: Arguments,
    wide: bool,
) -> Result<Reply> {
    const FROM_ADDRESS: u64 = 4;

    if args.dword(0) & FROM_ADDRESS == 0 {
        let reply = module_handle(uc, args[1], wide, false)?;
        let base = reply.result.value().unwrap_or(0);
        write_ptr_if_set(uc, call.arch, args[2], base)?;
        return Reply::value(u64::from(base != 0), reply.details);
    }
    let base = module_at(uc, args[1]);
    write_ptr_if_set(uc, call.arch, args[2], base.unwrap_or(0))?;
    return match base {
        Some(_) => Reply::status(1),
        None => set_error(uc, crate::windows::constants::ERROR_MOD_NOT_FOUND, 0),
    };
}

/// Returns the image that holds an address, mapped by the loader or not.
fn pc_to_file_header(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let mapped = uc.data().allocation_at(args[0]).map(|(base, _)| base);
    let base = module_at(uc, args[0]).or(mapped).unwrap_or(0);
    write_ptr_if_set(uc, call.arch, args[1], base)?;
    return Reply::status(base);
}

/// The calls a compiler runtime makes before `main`. Loaders start with one,
/// and so does the runtime VMProtect embeds in what it protects.
pub fn handler(symbol: &str) -> Option<Handler> {
    return match symbol {
        "gettickcount" => entry(get_tick_count, 0),
        "gettickcount64" => entry(get_tick_count64, 0),
        "queryperformancecounter" | "rtlqueryperformancecounter" => {
            entry(query_performance_counter, 1)
        }
        "queryperformancefrequency" | "rtlqueryperformancefrequency" => entry(
            |uc, _, args| {
                write_u64_if_set(uc, args[0], CLOCK_FREQUENCY)?;
                return Reply::status(1);
            },
            1,
        ),
        "getsystemtimeasfiletime" | "getsystemtimepreciseasfiletime" => {
            entry(get_system_time_as_file_time, 1)
        }
        "getthreadtimes" => entry(get_thread_times, 5),
        "sleep" => entry(sleep, 1),
        "sleepex" => entry(sleep, 2),
        "ntdelayexecution" => entry(nt_delay_execution, 2),
        "getcommandlinea" => entry(|uc, _, _| get_command_line(uc, false), 0),
        "getcommandlinew" => entry(|uc, _, _| get_command_line(uc, true), 0),
        "getenvironmentstrings" | "getenvironmentstringsa" => {
            entry(|uc, _, _| get_environment_strings(uc, false), 0)
        }
        "getenvironmentstringsw" => entry(|uc, _, _| get_environment_strings(uc, true), 0),
        "getenvironmentvariablea" => {
            entry(|uc, _, args| get_environment_variable(uc, args, false), 3)
        }
        "getenvironmentvariablew" => {
            entry(|uc, _, args| get_environment_variable(uc, args, true), 3)
        }
        "getstartupinfoa" | "getstartupinfow" => entry(get_startup_info, 1),
        "getsysteminfo" => entry(|uc, call, args| get_system_info(uc, call, args, false), 1),
        "getnativesysteminfo" => entry(|uc, call, args| get_system_info(uc, call, args, true), 1),
        "isprocessorfeaturepresent" | "rtlisprocessorfeaturepresent" => entry(
            |_, _, args| Reply::status(PROCESSOR_FEATURES.contains(&args.dword(0)).into()),
            1,
        ),
        "getstdhandle" => entry(get_std_handle, 1),
        "setstdhandle" => entry(set_std_handle, 2),
        "getfiletype" => entry(get_file_type, 1),
        "sethandlecount" => entry(|_, _, args| Reply::status(args.dword(0)), 1),
        "setunhandledexceptionfilter" => entry(set_unhandled_exception_filter, 1),
        "initializeslisthead" | "rtlinitializeslisthead" => entry(
            |uc, call, args| {
                uc.mem_write(args[0], &vec![0; 2 * call.arch.ptr_len()])?;
                return Reply::status(0);
            },
            1,
        ),
        "tlsalloc" => entry(|uc, _, _| allocate_slot(uc, false), 0),
        "flsalloc" => entry(|uc, _, _| allocate_slot(uc, true), 1),
        "tlsfree" => entry(|uc, _, args| free_slot(uc, args, false), 1),
        "flsfree" => entry(|uc, _, args| free_slot(uc, args, true), 1),
        "tlsgetvalue" => entry(|uc, _, args| slot_value(uc, args, false), 1),
        "flsgetvalue" => entry(|uc, _, args| slot_value(uc, args, true), 1),
        // The newer variant leaves the last error alone.
        "flsgetvalue2" => entry(
            |uc, _, args| {
                let value = slots(uc, true).get(args.dword(0));
                return Reply::status(value.unwrap_or(0));
            },
            1,
        ),
        "tlssetvalue" => entry(|uc, _, args| set_slot_value(uc, args, false), 2),
        "flssetvalue" => entry(|uc, _, args| set_slot_value(uc, args, true), 2),
        // Encoding only has to undo itself, so it leaves the pointer readable.
        "encodepointer"
        | "decodepointer"
        | "encodesystempointer"
        | "decodesystempointer"
        | "rtlencodepointer"
        | "rtldecodepointer"
        | "rtlencodesystempointer"
        | "rtldecodesystempointer" => entry(|_, _, args| Reply::status(args[0]), 1),
        "interlockedincrement" => entry(
            |uc, _, args| Reply::status(interlocked(uc, args, |value| value.wrapping_add(1))?.1),
            1,
        ),
        "interlockeddecrement" => entry(
            |uc, _, args| Reply::status(interlocked(uc, args, |value| value.wrapping_sub(1))?.1),
            1,
        ),
        "interlockedexchange" => entry(
            |uc, _, args| Reply::status(interlocked(uc, args, |_| args[1] as u32)?.0),
            2,
        ),
        "interlockedexchangeadd" => entry(
            |uc, _, args| {
                let added = |value: u32| value.wrapping_add(args[1] as u32);
                return Reply::status(interlocked(uc, args, added)?.0);
            },
            2,
        ),
        "interlockedcompareexchange" => entry(
            |uc, _, args| {
                let exchanged = |value: u32| {
                    if value == args[2] as u32 {
                        args[1] as u32
                    } else {
                        value
                    }
                };
                return Reply::status(interlocked(uc, args, exchanged)?.0);
            },
            3,
        ),
        "getacp" => entry(|_, _, _| Reply::status(text::ANSI_CODE_PAGE), 0),
        "getoemcp" => entry(|_, _, _| Reply::status(text::OEM_CODE_PAGE), 0),
        "isvalidcodepage" => entry(
            |_, _, args| Reply::status(CodePage::from_number(args.dword(0)).is_some().into()),
            1,
        ),
        "getcpinfo" => entry(get_cp_info, 2),
        "multibytetowidechar" => entry(multi_byte_to_wide_char, 6),
        "widechartomultibyte" => entry(wide_char_to_multi_byte, 8),
        "getstringtypew" => entry(get_string_type_w, 4),
        "getstringtypea" | "getstringtypeexa" => entry(
            |uc, call, args| get_string_type_ex(uc, call, args, false),
            5,
        ),
        "getstringtypeexw" => entry(|uc, call, args| get_string_type_ex(uc, call, args, true), 5),
        "lcmapstringa" => entry(|uc, call, args| map_string(uc, call, args, false), 6),
        "lcmapstringw" => entry(|uc, call, args| map_string(uc, call, args, true), 6),
        "lcmapstringex" => entry(|uc, call, args| map_string(uc, call, args, true), 9),
        "getlocaleinfoa" => entry(|uc, _, args| get_locale_info(uc, args, false), 4),
        "getlocaleinfow" | "getlocaleinfoex" => {
            entry(|uc, _, args| get_locale_info(uc, args, true), 4)
        }
        "getuserdefaultlcid"
        | "getsystemdefaultlcid"
        | "getthreadlocale"
        | "getuserdefaultlangid"
        | "getsystemdefaultlangid"
        | "getuserdefaultuilanguage"
        | "getsystemdefaultuilanguage" => entry(|_, _, _| Reply::status(LOCALE), 0),
        "isvalidlocale" => entry(
            |_, _, args| Reply::status((args.dword(0) == LOCALE).into()),
            2,
        ),
        "isvalidlocalename" => entry(
            |uc, _, args| {
                let name = read_utf16(uc, args[0])?;
                return Reply::status(name.eq_ignore_ascii_case(LOCALE_NAME).into());
            },
            1,
        ),
        "getuserdefaultlocalename" | "getsystemdefaultlocalename" => entry(
            |uc, _, args| {
                let name = utf16_bytes(&format!("{}\0", LOCALE_NAME));
                return fill(uc, args[0], args.dword(1).max(1), &name, 2);
            },
            2,
        ),
        "isthreadafiber" => entry(|_, _, _| Reply::status(0), 0),
        // The runtime asks how to end. Without a package that is ExitProcess.
        "apppolicygetprocessterminationmethod" => entry(
            |uc, _, args| {
                write_u32_if_set(uc, args[1], 0)?;
                return Reply::status(0);
            },
            2,
        ),
        "rtlpctofileheader" => entry(pc_to_file_header, 2),
        "getmodulehandleexa" => entry(
            |uc, call, args| get_module_handle_ex(uc, call, args, false),
            3,
        ),
        "getmodulehandleexw" => entry(
            |uc, call, args| get_module_handle_ex(uc, call, args, true),
            3,
        ),
        _ => None,
    };
}

#[cfg(test)]
mod tests {
    use std::time::Duration;

    use x86rc_emu::Permission;

    use super::*;
    use crate::arch::{Arch, BIT32, BIT64};
    use crate::guest::read_u64;
    use crate::report::EventKind;
    use crate::testing::{call, engine, place};
    use crate::tracer::testing::{process, run, LEAVE, MODES, OUTSIDE};
    use crate::tracer::TimeLimit;

    const PLATFORMS: [&Arch; 2] = [&BIT64, &BIT32];

    fn guest_text(uc: &Engine, address: u64, width: usize) -> Vec<u8> {
        return read_units(uc, address, width, 0x1000).unwrap();
    }

    #[test]
    fn waiting_loops_end_and_sleeping_takes_time() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            let first = call(&mut uc, "gettickcount", &[]).unwrap();
            let mut reads = 0;
            while call(&mut uc, "gettickcount", &[]).unwrap() < first + 500 {
                reads += 1;
                assert!(reads < 1000);
            }
            let (before, stamp) = (place(&mut uc, &[0; 8]), uc.data().trace.timestamp);
            let after = place(&mut uc, &[0; 8]);
            call(&mut uc, "queryperformancecounter", &[before]);
            assert_eq!(call(&mut uc, "sleep", &[2000]), Some(0));
            call(&mut uc, "queryperformancecounter", &[after]);
            let elapsed = read_u64(&uc, after).unwrap() - read_u64(&uc, before).unwrap();
            assert!((20_000_000..20_100_000).contains(&elapsed));
            assert_eq!(uc.data().trace.timestamp - stamp, 6_000_000_000);
        }
    }

    #[test]
    fn a_thread_has_run_for_as_long_as_the_clock() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            call(&mut uc, "sleep", &[3]);
            let times = place(&mut uc, &[0xCC; 32]);
            let thread = arch.mask - 1;
            let arguments = [thread, times, times + 8, times + 16, times + 24];
            assert_eq!(call(&mut uc, "getthreadtimes", &arguments), Some(1));
            let time = |index: u64| read_u64(&uc, times + 8 * index).unwrap();
            assert_eq!([time(0), time(1), time(2)], [SYSTEM_TIME, 0, 0]);
            assert!((30_000..31_000).contains(&time(3)), "{}", time(3));
            let arguments = [0x1234, times, times, times, times];
            assert_eq!(call(&mut uc, "getthreadtimes", &arguments), Some(0));
            assert_eq!(uc.data().process.last_error, ERROR_INVALID_HANDLE);
        }
    }

    #[test]
    fn the_clocks_of_the_shared_page_move() {
        #[rustfmt::skip]
        let wait = [
            0x8B, 0x04, 0x25, 0x20, 0x03, 0xFE, 0x7F, // mov eax, [7FFE0320h]
            0x8D, 0x58, 0x14, // lea ebx, [eax+14h]
            0x8B, 0x04, 0x25, 0x20, 0x03, 0xFE, 0x7F, // again: mov eax, [7FFE0320h]
            0x39, 0xD8, // cmp eax, ebx
            0x72, 0xF5, // jb again
        ];
        for arch in PLATFORMS {
            for mode in MODES {
                let mut uc = process(arch, &[&wait[..], &LEAVE].concat());
                if arch.bits == 64 {
                    uc.mem_map(KUSER_SHARED_DATA_BASE, PAGE_SIZE, Permission::ALL)
                        .unwrap();
                }
                uc.data_mut().trace.time_limit = Some(TimeLimit::new(Duration::from_secs(5)));
                let before = call(&mut uc, "gettickcount64", &[]).unwrap();
                assert_eq!(run(&mut uc, mode), (EventKind::ModuleExit, OUTSIDE));

                // All clocks agree, and a tick is 15.625 ms long.
                let after = call(&mut uc, "gettickcount64", &[]).unwrap();
                assert!((300..400).contains(&(after - before)));
                let ticks = read_u64(&uc, KUSER_SHARED_DATA_BASE + 0x320).unwrap();
                assert!((after - 18..after).contains(&(ticks * 1000 / 64)));
                let time = place(&mut uc, &[0; 8]);
                call(&mut uc, "getsystemtimeasfiletime", &[time]);
                let system = read_u64(&uc, KUSER_SHARED_DATA_BASE + 0x14).unwrap();
                assert!(read_u64(&uc, time).unwrap() - system < 100_000);
            }
        }
    }

    #[test]
    fn a_wait_without_end_is_declined() {
        let mut uc = engine(&BIT64);
        assert_eq!(call(&mut uc, "sleep", &[INFINITE]), None);
    }

    #[test]
    fn a_program_ends_through_exit_process() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            let policy = place(&mut uc, &[0xCC; 8]);
            // -4 is the token of the process.
            let request = [arch.mask - 3, policy];
            let status = call(&mut uc, "apppolicygetprocessterminationmethod", &request);
            assert_eq!(status, Some(0));
            assert_eq!(read_u64(&uc, policy).unwrap(), 0xCCCC_CCCC_0000_0000);
        }
    }

    #[test]
    fn native_delays_move_the_clock() {
        let mut uc = engine(&BIT64);
        let interval = place(&mut uc, &(-5_000_000i64).to_le_bytes());
        let before = call(&mut uc, "gettickcount64", &[]).unwrap();
        assert_eq!(call(&mut uc, "ntdelayexecution", &[0, interval]), Some(0));
        let after = call(&mut uc, "gettickcount64", &[]).unwrap();
        assert_eq!(after - before, 501);
    }

    /// Go programs read the error there instead of calling the function.
    #[test]
    fn the_last_error_is_in_the_thread_block() {
        for (arch, offset) in [(&BIT64, 0x68), (&BIT32, 0x34)] {
            let mut uc = engine(arch);
            uc.mem_map(arch.teb_base, PAGE_SIZE, Permission::ALL)
                .unwrap();
            let address = arch.teb_base + offset;
            call(&mut uc, "setlasterror", &[0x1234]);
            assert_eq!(read_uint(&uc, address, 4).unwrap(), 0x1234);
            assert_eq!(call(&mut uc, "closehandle", &[0x999]), Some(0));
            assert_eq!(read_uint(&uc, address, 4).unwrap(), ERROR_INVALID_HANDLE);
            write_uint(&mut uc, address, 0x77, 4).unwrap();
            assert_eq!(call(&mut uc, "getlasterror", &[]), Some(0x77));
        }
    }

    #[test]
    fn slots_are_reused_and_separate() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            let thread = call(&mut uc, "tlsalloc", &[]).unwrap();
            let fiber = call(&mut uc, "flsalloc", &[0]).unwrap();
            assert_eq!(call(&mut uc, "tlssetvalue", &[thread, 0x1234]), Some(1));
            assert_eq!(call(&mut uc, "tlsgetvalue", &[thread]), Some(0x1234));
            assert_eq!(call(&mut uc, "flsgetvalue", &[fiber]), Some(0));
            assert_eq!(call(&mut uc, "tlsfree", &[thread]), Some(1));
            assert_eq!(call(&mut uc, "tlsfree", &[thread]), Some(0));
            assert_eq!(uc.data().process.last_error, ERROR_INVALID_PARAMETER);
            assert_eq!(call(&mut uc, "tlssetvalue", &[thread, 1]), Some(0));
            assert_eq!(call(&mut uc, "tlsalloc", &[]), Some(thread));
            assert_eq!(call(&mut uc, "tlsgetvalue", &[thread]), Some(0));
        }
    }

    #[test]
    fn the_thread_block_holds_the_values_of_slots() {
        for (arch, first) in [(&BIT64, 0x1480), (&BIT32, 0xE10)] {
            let mut uc = engine(arch);
            uc.mem_map(arch.teb_base, 2 * PAGE_SIZE, Permission::ALL)
                .unwrap();
            for index in 0..66 {
                assert_eq!(call(&mut uc, "tlsalloc", &[]), Some(index));
            }
            let slot = arch.teb_base + first + 5 * arch.ptr;
            assert_eq!(call(&mut uc, "tlssetvalue", &[5, 0x1234]), Some(1));
            assert_eq!(read_ptr(&uc, arch, slot).unwrap(), 0x1234);
            write_uint(&mut uc, slot, 0x99, 4).unwrap();
            assert_eq!(call(&mut uc, "tlsgetvalue", &[5]), Some(0x99));
            assert_eq!(call(&mut uc, "tlsfree", &[5]), Some(1));
            assert_eq!(call(&mut uc, "tlsalloc", &[]), Some(5));
            assert_eq!(read_ptr(&uc, arch, slot).unwrap(), 0);
            // The rest is somewhere else, and so are those of fibers.
            assert_eq!(call(&mut uc, "tlssetvalue", &[65, 7]), Some(1));
            assert_eq!(call(&mut uc, "tlsgetvalue", &[65]), Some(7));
            assert_eq!(call(&mut uc, "flsalloc", &[0]), Some(0));
            assert_eq!(call(&mut uc, "flssetvalue", &[0, 7]), Some(1));
            let content = uc.mem_read_as_vec(slot - 5 * arch.ptr, 68 * arch.ptr_len());
            assert!(content.unwrap().iter().all(|byte| *byte == 0));
        }
    }

    #[test]
    fn slots_run_out() {
        let mut uc = engine(&BIT64);
        for index in 0..SLOT_LIMIT as u64 {
            assert_eq!(call(&mut uc, "tlsalloc", &[]), Some(index));
        }
        assert_eq!(call(&mut uc, "tlsalloc", &[]), Some(OUT_OF_INDEXES));
    }

    #[test]
    fn the_command_line_is_quoted_and_stays_in_place() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            let path = "C:\\my files\\app.exe".to_string();
            uc.data_mut().process.module_paths.insert(0, path);
            let narrow = call(&mut uc, "getcommandlinea", &[]).unwrap();
            let wide = call(&mut uc, "getcommandlinew", &[]).unwrap();
            assert_eq!(guest_text(&uc, narrow, 1), b"\"C:\\my files\\app.exe\"");
            assert_eq!(
                guest_text(&uc, wide, 2),
                utf16_bytes("\"C:\\my files\\app.exe\"")
            );
            assert_eq!(call(&mut uc, "getcommandlinew", &[]), Some(wide));
        }
    }

    #[test]
    fn the_environment_is_one_block_and_answers_by_name() {
        let mut uc = engine(&BIT64);
        let block = call(&mut uc, "getenvironmentstringsw", &[]).unwrap();
        assert!(guest_text(&uc, block, 2).starts_with(&utf16_bytes("ALLUSERSPROFILE=")));
        let (name, output) = (place(&mut uc, b"SYSTEMROOT\0"), place(&mut uc, &[0xCC; 32]));
        assert_eq!(
            call(&mut uc, "getenvironmentvariablea", &[name, output, 4]),
            Some(11)
        );
        assert_eq!(
            call(&mut uc, "getenvironmentvariablea", &[name, output, 32]),
            Some(10)
        );
        assert_eq!(guest_text(&uc, output, 1), b"C:\\Windows");
        let missing = place(&mut uc, b"NOT_SET\0");
        assert_eq!(
            call(&mut uc, "getenvironmentvariablea", &[missing, output, 32]),
            Some(0)
        );
        assert_eq!(uc.data().process.last_error, ERROR_ENVVAR_NOT_FOUND);
    }

    #[test]
    fn structures_fit_the_buffer_of_the_caller() {
        for (arch, startup, system) in [(&BIT64, 104, 48), (&BIT32, 68, 36)] {
            let mut uc = engine(arch);
            for (name, size) in [("getstartupinfow", startup), ("getsysteminfo", system)] {
                let output = place(&mut uc, &[0xCC; 128]);
                call(&mut uc, name, &[output]);
                let written = uc.mem_read_as_vec(output, 128).unwrap();
                assert!(written[size..].iter().all(|byte| *byte == 0xCC), "{}", name);
                assert_ne!(written[size - 1], 0xCC, "{}", name);
            }
            let output = place(&mut uc, &[0; 128]);
            call(&mut uc, "getsysteminfo", &[output]);
            assert_eq!(read_uint(&uc, output + 4, 4).unwrap(), PAGE_SIZE);
            assert_eq!(read_ptr(&uc, arch, output + 8).unwrap(), REGION_ALIGNMENT);
        }
    }

    #[test]
    fn text_converts_both_ways() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            let (narrow, wide) = (place(&mut uc, b"caf\xE9\0"), place(&mut uc, &[0xCC; 64]));
            let decode = |capacity| [1252, 0, narrow, 0xFFFF_FFFF, wide, capacity];
            assert_eq!(call(&mut uc, "multibytetowidechar", &decode(0)), Some(5));
            assert_eq!(call(&mut uc, "multibytetowidechar", &decode(4)), Some(0));
            assert_eq!(uc.data().process.last_error, ERROR_INSUFFICIENT_BUFFER);
            assert_eq!(call(&mut uc, "multibytetowidechar", &decode(32)), Some(5));
            assert_eq!(guest_text(&uc, wide, 2), utf16_bytes("café"));
            let back = place(&mut uc, &[0xCC; 16]);
            let used = place(&mut uc, &[0xCC; 4]);
            let encode = [65001, 0, wide, 4, back, 16, 0, 0];
            assert_eq!(call(&mut uc, "widechartomultibyte", &encode), Some(5));
            assert_eq!(uc.mem_read_as_vec(back, 6).unwrap(), b"caf\xC3\xA9\xCC");
            let encode = [20127, 0, wide, 4, back, 16, 0, used];
            assert_eq!(call(&mut uc, "widechartomultibyte", &encode), Some(4));
            assert_eq!(uc.mem_read_as_vec(back, 4).unwrap(), b"caf?");
            assert_eq!(read_uint(&uc, used, 4).unwrap(), 1);
        }
    }

    #[test]
    fn case_and_types_use_every_argument() {
        for arch in PLATFORMS {
            let mut uc = engine(arch);
            let (text, output) = (place(&mut uc, b"aB1"), place(&mut uc, &[0; 16]));
            let map = [LOCALE, LCMAP_UPPERCASE, text, 3, output, 3];
            assert_eq!(call(&mut uc, "lcmapstringa", &map), Some(3));
            assert_eq!(uc.mem_read_as_vec(output, 4).unwrap(), b"AB1\0");
            let kinds = [LOCALE, CT_CTYPE1, text, 3, output];
            assert_eq!(call(&mut uc, "getstringtypea", &kinds), Some(1));
            let types = text::units(&uc.mem_read_as_vec(output, 6).unwrap());
            assert_eq!(types, [0x382, 0x381, 0x284]);
        }
    }

    #[test]
    fn locale_answers_come_as_text_or_number() {
        let mut uc = engine(&BIT64);
        let output = place(&mut uc, &[0; 32]);
        let page = [LOCALE, 0x1004, output, 16];
        assert_eq!(call(&mut uc, "getlocaleinfoa", &page), Some(5));
        assert_eq!(guest_text(&uc, output, 1), b"1252");
        let number = [LOCALE, 0x1004 | LOCALE_RETURN_NUMBER, output, 2];
        assert_eq!(call(&mut uc, "getlocaleinfow", &number), Some(2));
        assert_eq!(read_uint(&uc, output, 4).unwrap(), 1252);
        assert_eq!(
            call(&mut uc, "getlocaleinfow", &[LOCALE, 0x7777, output, 2]),
            Some(0)
        );
    }

    #[test]
    fn interlocked_calls_return_what_windows_returns() {
        let mut uc = engine(&BIT32);
        let value = place(&mut uc, &7u32.to_le_bytes());
        assert_eq!(call(&mut uc, "interlockedincrement", &[value]), Some(8));
        assert_eq!(
            call(&mut uc, "interlockedexchangeadd", &[value, 5]),
            Some(8)
        );
        assert_eq!(
            call(&mut uc, "interlockedcompareexchange", &[value, 1, 99]),
            Some(13)
        );
        assert_eq!(
            call(&mut uc, "interlockedcompareexchange", &[value, 1, 13]),
            Some(13)
        );
        assert_eq!(call(&mut uc, "interlockedexchange", &[value, 0]), Some(1));
        assert_eq!(
            call(&mut uc, "interlockeddecrement", &[value]),
            Some(0xFFFF_FFFF)
        );
    }

    #[test]
    fn standard_handles_can_be_replaced() {
        let mut uc = engine(&BIT32);
        let console = call(&mut uc, "getstdhandle", &[0xFFFF_FFF5]).unwrap();
        assert_eq!(
            call(&mut uc, "getfiletype", &[console]),
            Some(FILE_TYPE_CHAR)
        );
        assert_eq!(call(&mut uc, "setstdhandle", &[0xFFFF_FFF5, 0x77]), Some(1));
        assert_eq!(call(&mut uc, "getstdhandle", &[0xFFFF_FFF5]), Some(0x77));
        assert_eq!(
            call(&mut uc, "getfiletype", &[0x77]),
            Some(FILE_TYPE_UNKNOWN)
        );
        assert_eq!(call(&mut uc, "getstdhandle", &[1]), Some(BIT32.mask));
    }
}
