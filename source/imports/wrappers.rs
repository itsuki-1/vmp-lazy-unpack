use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use iced_x86::{Instruction, Mnemonic, Register};
use object::pe::IMAGE_DIRECTORY_ENTRY_EXCEPTION;
use x86rc_emu::{Access, Context, Engine, MemoryHook, Permission};

use crate::arch::{for_pe, Arch, BIT32, XMM};
use crate::binary::{clamped_slice, read_u32};
use crate::error::{error, Result};
use crate::guest;
use crate::imports::{Destinations, Patch, PatchKind, Symbol, UnresolvedCall};
use crate::pe::{Pe, Section};
use crate::windows::{new_engine, round_down, PAGE_SIZE};
use crate::x86::{self, BranchKind};

mod bit32;
mod bit64;
#[cfg(test)]
pub(super) mod synthetic;

const STACK: u64 = 0x6000_0000;
const STACK_SIZE: u64 = 0x2_0000;
const STACK_PAGES: usize = (STACK_SIZE / PAGE_SIZE) as usize;
const STACK_POINTER: u64 = STACK + 0x1_8000;
const CALLER_SIZE: usize = 256;
const INSTRUCTION_LIMIT: usize = 4000;
const SHORTEST_BRANCH: u64 = 6;
const LONGEST_SITE: u64 = 7;
const DECODE_WINDOW: u64 = 4096;
const DECODE_OVERLAP: u64 = 14;
const NOP: u8 = 0x90;
const CALL: u8 = 0xE8;
const RUNTIME_FUNCTION_SIZE: usize = 12;
/// The protector lists its virtual machine as one function of megabytes.
const LARGEST_FUNCTION: u64 = 0x10_0000;
/// More space than this between two listed functions is not compiled code.
const LARGEST_GAP: u64 = 0x1000;
const FLAGS: [u64; 3] = [0x202, 0x247, 0xA92];

struct Profile {
    scratch: &'static [x86rc_emu::Register],
    encoding_order: &'static [x86rc_emu::Register],
    xmm_count: usize,
    /// The shortest instructions that load an import into a register.
    load_length: u64,
    accumulator_load_length: u64,
    retarget: fn(&Patch, u64) -> Result<Option<Vec<u8>>>,
}

#[derive(Clone, Debug)]
pub struct WrapperRecord {
    pub module: String,
    pub symbol: Symbol,
    /// The slot a wrapper has to read to be taken for this import. Without
    /// one, reaching the target is enough.
    pub slot_rva: Option<u64>,
    /// Where a wrapper leads: to the import, or to a function in the image
    /// that stands in for it.
    pub target: u64,
    pub emu_address: u64,
}

/// The call sites with a wrapper: those that lead to one of the records, and
/// those in the code of the program that have to stay as they are.
#[derive(Default)]
pub struct WrappedCalls {
    pub patches: Vec<Patch>,
    pub unresolved: Vec<UnresolvedCall>,
    /// The start and end of all of them, sorted.
    pub sites: Vec<(u64, u64)>,
}

fn indirect_opcode(mnemonic: Mnemonic) -> [u8; 2] {
    return if mnemonic == Mnemonic::Call {
        [0xFF, 0x15]
    } else {
        [0xFF, 0x25]
    };
}

/// What registers, flags and stack hold when a probe starts. Every call site
/// is probed with several of these, to notice results that depend on them.
struct Seed {
    registers: Vec<(x86rc_emu::Register, u64)>,
    vectors: Vec<(x86rc_emu::Register, [u8; 16])>,
    flags: u64,
    /// The pattern repeats every 256 bytes, so all pages of a stack are equal.
    stack_page: Vec<u8>,
}

struct State {
    arch: &'static Arch,
    base: u64,
    code_ranges: Vec<(u64, u64)>,
    slots: Vec<u64>,
    apis: HashMap<u64, Vec<usize>>,
    verdicts: HashMap<u64, Verdict>,
    mapped_size: u64,
    site: Site,
    seed: Rc<Seed>,
    /// The stack pages that have been filled for the current probe.
    prepared: [bool; STACK_PAGES],
    api: Option<u64>,
    resumed: Option<u64>,
    /// Whether the last instruction was a `ret`.
    returned: bool,
    elsewhere: Option<Elsewhere>,
    trace: Vec<u64>,
    reads: Vec<(u64, usize)>,
    used: HashSet<u64>,
}

/// What a probe does with an instruction.
#[derive(Clone, Copy, PartialEq)]
enum Verdict {
    Refuse,
    Run,
    Return,
}

#[derive(Clone, Copy, PartialEq)]
enum StubKind {
    Call,
    Jump,
    Load { register: u8 },
}

#[derive(PartialEq)]
struct Accepted {
    length: usize,
    record: usize,
    trace: Vec<u64>,
    reads: Vec<(u64, usize)>,
    stub: StubKind,
}

/// A wrapper that hands over as an import call or jump does, but to an
/// address that is not a known import.
#[derive(Clone, Copy, PartialEq)]
struct Elsewhere {
    target: u64,
    site_end: u64,
}

#[derive(PartialEq)]
enum Finding {
    Import(Accepted),
    Elsewhere(Elsewhere),
}

struct WrapperOracle {
    uc: Engine<State>,
    context: Context,
    arch: &'static Arch,
    records: Vec<WrapperRecord>,
    seeds: [Rc<Seed>; FLAGS.len()],
}

/// What the instruction in front of a call has to do with the call site.
#[derive(Clone, Copy, Default, PartialEq)]
enum Prefix {
    #[default]
    Apart,
    /// It moves the stack pointer, and the wrapper has to make up for that.
    /// So the stack shows whether it belongs to the site.
    Stack,
    /// Nothing shows whether a nop belongs to the site.
    Nop,
}

/// One way to read the code around a call as a replaced import instruction.
#[derive(Clone, Copy, Default)]
struct Site {
    start: u64,
    call: u64,
    call_end: u64,
    prefix: Prefix,
}

struct Scan<'a> {
    pe: &'a Pe,
    image: &'a [u8],
    arch: &'static Arch,
    base: u64,
    oracle: WrapperOracle,
    /// All sections that can hold wrappers. The protector also puts some into
    /// the space that a virtualized function left in the program.
    code_ranges: Vec<(u64, u64)>,
    /// The patches of the current section, each with the byte that is only
    /// assumed to belong to its site, and the places among such bytes where
    /// code is entered.
    found: Vec<(Patch, Option<u64>)>,
    entries: HashSet<u64>,
    patches: Vec<Patch>,
    /// The start of every wrapper that leads to an import.
    wrappers: Vec<u64>,
    unresolved: Vec<UnresolvedCall>,
    sites: Vec<(u64, u64)>,
}

fn profile_of(arch: &Arch) -> &'static Profile {
    if arch.machine == BIT32.machine {
        return &bit32::PROFILE;
    }
    return &bit64::PROFILE;
}

fn virtual_range(base: u64, section: &Section) -> (u64, u64) {
    let start = base + u64::from(section.virtual_address);
    return (start, start + u64::from(section.virtual_size));
}

fn prefixed(instruction: &Instruction) -> bool {
    let mnemonic = instruction.mnemonic();
    return instruction.has_lock_prefix()
        || (instruction.has_repne_prefix()
            && (matches!(mnemonic, Mnemonic::Call | Mnemonic::Ret) || x86::is_jump(mnemonic)))
        || (instruction.has_repe_prefix() && mnemonic == Mnemonic::Ret)
        || (matches!(mnemonic, Mnemonic::Call | Mnemonic::Jmp)
            && (instruction.segment_prefix() == Register::DS || x86::is_far_branch(instruction)));
}

const SUPPORTED: [Mnemonic; 98] = [
    Mnemonic::Mov,
    Mnemonic::Movzx,
    Mnemonic::Movsx,
    Mnemonic::Movsxd,
    Mnemonic::Lea,
    Mnemonic::Xchg,
    Mnemonic::Push,
    Mnemonic::Pop,
    Mnemonic::Pushfq,
    Mnemonic::Popfq,
    Mnemonic::Pushfd,
    Mnemonic::Popfd,
    Mnemonic::Call,
    Mnemonic::Jmp,
    Mnemonic::Ret,
    Mnemonic::Nop,
    Mnemonic::Add,
    Mnemonic::Sub,
    Mnemonic::Adc,
    Mnemonic::Sbb,
    Mnemonic::Xor,
    Mnemonic::And,
    Mnemonic::Or,
    Mnemonic::Not,
    Mnemonic::Neg,
    Mnemonic::Inc,
    Mnemonic::Dec,
    Mnemonic::Shl,
    Mnemonic::Shr,
    Mnemonic::Sar,
    Mnemonic::Rol,
    Mnemonic::Ror,
    Mnemonic::Rcl,
    Mnemonic::Rcr,
    Mnemonic::Shld,
    Mnemonic::Shrd,
    Mnemonic::Bswap,
    Mnemonic::Imul,
    Mnemonic::Mul,
    Mnemonic::Test,
    Mnemonic::Cmp,
    Mnemonic::Bt,
    Mnemonic::Btc,
    Mnemonic::Btr,
    Mnemonic::Bts,
    Mnemonic::Clc,
    Mnemonic::Stc,
    Mnemonic::Cmc,
    Mnemonic::Sete,
    Mnemonic::Setne,
    Mnemonic::Seta,
    Mnemonic::Setae,
    Mnemonic::Setb,
    Mnemonic::Setbe,
    Mnemonic::Setg,
    Mnemonic::Setge,
    Mnemonic::Setl,
    Mnemonic::Setle,
    Mnemonic::Seto,
    Mnemonic::Setno,
    Mnemonic::Sets,
    Mnemonic::Setns,
    Mnemonic::Setp,
    Mnemonic::Setnp,
    Mnemonic::Cmove,
    Mnemonic::Cmovne,
    Mnemonic::Cmova,
    Mnemonic::Cmovae,
    Mnemonic::Cmovb,
    Mnemonic::Cmovbe,
    Mnemonic::Cmovg,
    Mnemonic::Cmovge,
    Mnemonic::Cmovl,
    Mnemonic::Cmovle,
    Mnemonic::Cmovo,
    Mnemonic::Cmovno,
    Mnemonic::Cmovs,
    Mnemonic::Cmovns,
    Mnemonic::Cmovp,
    Mnemonic::Cmovnp,
    Mnemonic::Ja,
    Mnemonic::Jae,
    Mnemonic::Jb,
    Mnemonic::Jbe,
    Mnemonic::Je,
    Mnemonic::Jne,
    Mnemonic::Jg,
    Mnemonic::Jge,
    Mnemonic::Jl,
    Mnemonic::Jle,
    Mnemonic::Jo,
    Mnemonic::Jno,
    Mnemonic::Js,
    Mnemonic::Jns,
    Mnemonic::Jp,
    Mnemonic::Jnp,
    Mnemonic::Jrcxz,
    Mnemonic::Jecxz,
];

fn supported(instruction: &Instruction) -> bool {
    return SUPPORTED.contains(&instruction.mnemonic()) && !prefixed(instruction);
}

fn stop(uc: &mut Engine<State>) {
    uc.emu_stop();
}

fn instruction_verdict(uc: &Engine<State>, address: u64, size: u32) -> Option<Verdict> {
    let state = uc.data();
    if u64::from(size) > state.mapped_size {
        return None;
    }
    let bytes = uc.mem_read_as_vec(address, size as usize).ok()?;
    return Some(match x86::decode(state.arch.bits, &bytes, address) {
        Some(instruction) if !supported(&instruction) => Verdict::Refuse,
        Some(instruction) if instruction.mnemonic() == Mnemonic::Ret => Verdict::Return,
        Some(_) => Verdict::Run,
        None => Verdict::Refuse,
    });
}

impl Seed {
    fn new(arch: &Arch, number: usize) -> Seed {
        let registers = arch.movable().map(|(_, register)| register);
        let vectors = &XMM[..profile_of(arch).xmm_count];
        let mut values = (1..).map(|position| {
            if number == 0 {
                return 0;
            }
            return (0x0102_0304_0506_0708 * position + number as u64 * 0x1738_59AB) & arch.mask;
        });
        return Seed {
            registers: registers.zip(&mut values).collect(),
            vectors: vectors
                .iter()
                .zip(&mut values)
                .map(|(&register, value)| (register, u128::from(value).to_le_bytes()))
                .collect(),
            flags: FLAGS[number],
            stack_page: (0..PAGE_SIZE as usize)
                .map(|index| (index * 37 + number * 71) as u8)
                .collect(),
        };
    }
}

/// Fills the stack pages of an access that the current probe has not used
/// before. Filling the whole stack takes longer than most probes run.
fn prepare_stack(uc: &mut Engine<State>, address: u64, size: u64) -> x86rc_emu::Result<()> {
    let pages = round_down(address, PAGE_SIZE)..address.saturating_add(size);
    for page in pages.step_by(PAGE_SIZE as usize) {
        if !(STACK..STACK + STACK_SIZE).contains(&page) {
            continue;
        }
        let state = uc.data_mut();
        let index = ((page - STACK) / PAGE_SIZE) as usize;
        if !std::mem::replace(&mut state.prepared[index], true) {
            let seed = Rc::clone(&state.seed);
            uc.mem_write(page, &seed.stack_page)?;
        }
    }
    return Ok(());
}

/// Whether the vector registers, the flags and the stack of the caller are
/// as they were when the probe started.
fn surroundings_kept(uc: &Engine<State>) -> Result<bool> {
    let seed = &uc.data().seed;
    for (register, value) in &seed.vectors {
        if uc.reg_read_long(*register)?[..] != value[..] {
            return Ok(false);
        }
    }
    let caller = uc.mem_read_as_vec(STACK_POINTER, CALLER_SIZE)?;
    return Ok(uc.reg_read(x86rc_emu::Register::Eflags)? == seed.flags
        && caller == seed.stack_page[..CALLER_SIZE]);
}

/// How control left the wrapper and where the site ends, if everything is as
/// after an import call or jump in its place. That may only have changed the
/// registers which belong to the called function.
fn departure(uc: &Engine<State>) -> Result<Option<(StubKind, u64)>> {
    let state = uc.data();
    let stack = uc.reg_read(state.arch.sp)?;
    let (stub, end) = if stack == STACK_POINTER {
        let Some(end) = state.site.jump_end() else {
            return Ok(None);
        };
        (StubKind::Jump, end)
    } else if stack == STACK_POINTER - state.arch.ptr {
        (StubKind::Call, guest::read_ptr(uc, state.arch, stack)?)
    } else {
        return Ok(None);
    };
    if !state.site.can_end_at(end, SHORTEST_BRANCH) {
        return Ok(None);
    }
    let scratch = profile_of(state.arch).scratch;
    for (register, value) in &state.seed.registers {
        if !scratch.contains(register) && uc.reg_read(*register)? != *value {
            return Ok(None);
        }
    }
    return Ok(surroundings_kept(uc)?.then_some((stub, end)));
}

/// The register that holds an import after the wrapper returned, and that
/// import, if everything else is as before.
fn loaded_import(uc: &Engine<State>, end: u64) -> Result<Option<(u8, u64)>> {
    let state = uc.data();
    let profile = profile_of(state.arch);
    let mut loaded = None;
    for (register, value) in &state.seed.registers {
        let current = uc.reg_read(*register)?;
        if current == *value {
            continue;
        }
        let order = profile.encoding_order;
        let code = order.iter().position(|known| known == register);
        let single_import = loaded.is_none() && state.apis.contains_key(&current);
        let Some(code) = code.filter(|_| single_import) else {
            return Ok(None);
        };
        loaded = Some((code as u8, current));
    }
    let shortest = match loaded {
        Some((0, _)) => profile.accumulator_load_length,
        _ => profile.load_length,
    };
    let kept = uc.reg_read(state.arch.sp)? == STACK_POINTER
        && state.site.can_end_at(end, shortest)
        && surroundings_kept(uc)?;
    return Ok(loaded.filter(|_| kept));
}

/// Remembers where a wrapper went to with a `ret`, if it left as an import
/// call does. The probe goes on, because that may still lead to an import.
fn note_departure(uc: &mut Engine<State>, target: u64) {
    let state = uc.data_mut();
    if !std::mem::take(&mut state.returned) || state.elsewhere.is_some() {
        return;
    }
    if let Ok(Some((_, site_end))) = departure(uc) {
        uc.data_mut().elsewhere = Some(Elsewhere { target, site_end });
    }
}

fn on_code(uc: &mut Engine<State>, address: u64, size: u32) {
    let state = uc.data_mut();
    if state.apis.contains_key(&address) {
        state.api = Some(address);
        return stop(uc);
    }
    if state.site.call_end <= address && address <= state.site.start + LONGEST_SITE {
        state.resumed = Some(address);
        return stop(uc);
    }
    note_departure(uc, address);
    let state = uc.data_mut();
    if !is_within(&state.code_ranges, address) {
        return stop(uc);
    }
    state.trace.push(address);
    let verdict = match state.verdicts.get(&address) {
        Some(&verdict) => verdict,
        None => {
            let Some(verdict) = instruction_verdict(uc, address, size) else {
                return stop(uc);
            };
            uc.data_mut().verdicts.insert(address, verdict);
            verdict
        }
    };
    uc.data_mut().returned = verdict == Verdict::Return;
    if verdict == Verdict::Refuse {
        stop(uc);
    }
}

fn on_write(
    uc: &mut Engine<State>,
    _kind: Access,
    address: u64,
    size: usize,
    _value: i64,
) -> x86rc_emu::Result<bool> {
    prepare_stack(uc, address, size as u64)?;
    if address < STACK || address + size as u64 > STACK_POINTER + uc.data().arch.ptr {
        stop(uc);
    }
    return Ok(true);
}

fn on_read(
    uc: &mut Engine<State>,
    _kind: Access,
    address: u64,
    size: usize,
    _value: i64,
) -> x86rc_emu::Result<bool> {
    prepare_stack(uc, address, size as u64)?;
    let state = uc.data_mut();
    state.reads.push((address, size));
    let Some(last_slot) = (address + size as u64).checked_sub(state.arch.ptr) else {
        return Ok(true);
    };
    let first = state.slots.partition_point(|&slot| slot < address);
    let count = state.slots[first..].partition_point(|&slot| slot <= last_slot);
    for &slot in &state.slots[first..first + count] {
        state.used.insert(slot - state.base);
    }
    return Ok(true);
}

fn on_invalid(
    uc: &mut Engine<State>,
    _kind: Access,
    _address: u64,
    _size: usize,
    _value: i64,
) -> x86rc_emu::Result<bool> {
    stop(uc);
    return Ok(false);
}

impl WrapperOracle {
    fn new(pe: &Pe, image: &[u8], records: &[WrapperRecord]) -> Result<WrapperOracle> {
        let arch = for_pe(pe)?;
        let base = pe.optional_header.image_base;
        let slots: BTreeSet<u64> = records
            .iter()
            .filter_map(|record| record.slot_rva)
            .map(|slot| base + slot)
            .collect();
        let mut apis: HashMap<u64, Vec<usize>> = HashMap::new();
        for (index, record) in records.iter().enumerate() {
            apis.entry(record.target).or_default().push(index);
        }
        let image_size = pe.image_size();
        let pages: BTreeSet<u64> = apis
            .keys()
            .filter(|address| !(base..base + image_size).contains(address))
            .map(|&address| round_down(address, PAGE_SIZE))
            .collect();
        let seeds = std::array::from_fn(|number| Rc::new(Seed::new(arch, number)));
        let state = State {
            arch,
            base,
            code_ranges: pe
                .sections
                .iter()
                .filter(|section| section.is_executable())
                .map(|section| virtual_range(base, section))
                .collect(),
            slots: slots.into_iter().collect(),
            apis,
            verdicts: HashMap::new(),
            mapped_size: image_size + STACK_SIZE + pages.len() as u64 * PAGE_SIZE,
            site: Site::default(),
            seed: Rc::clone(&seeds[0]),
            prepared: [false; STACK_PAGES],
            api: None,
            resumed: None,
            returned: false,
            elsewhere: None,
            trace: Vec::new(),
            reads: Vec::new(),
            used: HashSet::new(),
        };
        let mut uc = new_engine(arch, state);
        uc.mem_map(base, image_size, Permission::READ | Permission::EXEC)?;
        uc.mem_write(base, image)?;
        uc.mem_map(STACK, STACK_SIZE, Permission::ALL)?;
        for page in pages {
            uc.mem_map(page, PAGE_SIZE, Permission::READ | Permission::EXEC)?;
        }
        uc.add_code_hook(1, 0, |uc, address, size| {
            on_code(uc, address, size);
            Ok(())
        });
        uc.add_mem_hook(MemoryHook::Write, 1, 0, on_write);
        uc.add_mem_hook(MemoryHook::Read, 1, 0, on_read);
        uc.add_mem_hook(MemoryHook::Invalid, 1, 0, on_invalid);
        let context = uc.context_save();
        return Ok(WrapperOracle {
            uc,
            context,
            arch,
            records: records.to_vec(),
            seeds,
        });
    }

    fn probe(&mut self, site: &Site, seed: usize) -> Result<Option<Finding>> {
        let seed = Rc::clone(&self.seeds[seed]);
        self.uc.context_restore(&self.context);
        let state = self.uc.data_mut();
        state.site = *site;
        state.seed = Rc::clone(&seed);
        state.prepared = [false; STACK_PAGES];
        state.api = None;
        state.resumed = None;
        state.returned = false;
        state.elsewhere = None;
        state.trace.clear();
        state.reads.clear();
        state.used.clear();
        let ptr = self.arch.ptr;
        prepare_stack(&mut self.uc, STACK_POINTER - ptr, ptr + CALLER_SIZE as u64)?;
        for (register, value) in &seed.registers {
            self.uc.reg_write(*register, *value)?;
        }
        for (register, value) in &seed.vectors {
            self.uc.reg_write_long(*register, value)?;
        }
        self.uc.reg_write(x86rc_emu::Register::Eflags, seed.flags)?;
        self.uc.reg_write(self.arch.sp, STACK_POINTER)?;
        let outcome = self
            .uc
            .emu_start(site.start, None, None, Some(INSTRUCTION_LIMIT));
        if outcome.is_err() {
            // There may be no memory at the address the wrapper returned to.
            let target = self.uc.reg_read(self.arch.ip)?;
            note_departure(&mut self.uc, target);
        } else if let Some(accepted) = self.reached_import(site)? {
            return Ok(Some(Finding::Import(accepted)));
        }
        return Ok(self.uc.data().elsewhere.map(Finding::Elsewhere));
    }

    fn reached_import(&mut self, site: &Site) -> Result<Option<Accepted>> {
        let state = self.uc.data();
        let (api, stub, end) = match (state.api, state.resumed) {
            (Some(api), _) => {
                let Some((stub, end)) = departure(&self.uc)? else {
                    return Ok(None);
                };
                (api, stub, end)
            }
            (None, Some(end)) => {
                let Some((register, api)) = loaded_import(&self.uc, end)? else {
                    return Ok(None);
                };
                (api, StubKind::Load { register }, end)
            }
            _ => return Ok(None),
        };
        let Some(record) = state.apis.get(&api).and_then(|indices| {
            indices.iter().copied().find(|&index| {
                let slot = self.records[index].slot_rva;
                return slot.is_none_or(|slot| state.used.contains(&slot));
            })
        }) else {
            return Ok(None);
        };
        let state = self.uc.data_mut();
        return Ok(Some(Accepted {
            length: (end - site.start) as usize,
            record,
            trace: std::mem::take(&mut state.trace),
            reads: std::mem::take(&mut state.reads),
            stub,
        }));
    }

    fn resolve(&mut self, site: &Site) -> Result<Option<Finding>> {
        let Some(first) = self.probe(site, 0)? else {
            return Ok(None);
        };
        for seed in 1..self.seeds.len() {
            if self
                .probe(site, seed)?
                .is_none_or(|finding| finding != first)
            {
                return Ok(None);
            }
        }
        return Ok(Some(first));
    }
}

fn is_within(ranges: &[(u64, u64)], address: u64) -> bool {
    return ranges
        .iter()
        .any(|&(start, end)| start <= address && address < end);
}

fn starts_with_push_or_pop(code: &[u8]) -> bool {
    return matches!(code, [0x41, 0x50..=0x5F, ..] | [0x50..=0x5F, ..]);
}

impl Site {
    /// The ways to read a call, starting with the one to prefer.
    fn readings(
        previous: Option<(u64, usize, Mnemonic)>,
        call: u64,
        call_size: u64,
    ) -> Vec<Site> {
        let site = |start, prefix| Site {
            start,
            call,
            call_end: call + call_size,
            prefix,
        };
        let apart = site(call, Prefix::Apart);
        let Some((start, size, mnemonic)) = previous else {
            return vec![apart];
        };
        if start + size as u64 != call {
            return vec![apart];
        }
        return match mnemonic {
            Mnemonic::Push | Mnemonic::Pop if size <= 2 => vec![site(start, Prefix::Stack), apart],
            Mnemonic::Pushfq | Mnemonic::Pushfd => vec![site(start, Prefix::Stack), apart],
            Mnemonic::Nop if size <= 2 => vec![apart, site(start, Prefix::Nop)],
            _ => vec![apart],
        };
    }

    fn can_end_at(&self, end: u64, shortest: u64) -> bool {
        let length = end.wrapping_sub(self.start);
        return end >= self.call_end && (shortest..=LONGEST_SITE).contains(&length);
    }

    /// The end of the site if it was a jump. A jump does not return to show
    /// it, but the protector fills up the length of the instruction it
    /// replaces, with a push in front of the call or with a byte behind it.
    /// A nop in front is more likely to align a function, whose first byte
    /// must not move.
    fn jump_end(&self) -> Option<u64> {
        return match self.prefix {
            Prefix::Apart => Some(self.call_end + 1),
            Prefix::Stack => Some(self.call_end),
            Prefix::Nop => None,
        };
    }

    /// The byte that a replacement covers without a proof that it belongs to
    /// the site. A branch to this byte is a proof that it does not.
    fn assumed_byte(&self, stub: StubKind) -> Option<u64> {
        return match self.prefix {
            Prefix::Apart if stub == StubKind::Jump => Some(self.call_end),
            Prefix::Nop => Some(self.call),
            _ => None,
        };
    }
}

impl<'a> Scan<'a> {
    fn resolve_candidate(
        &mut self,
        previous: Option<(u64, usize, Mnemonic)>,
        address: u64,
        call_size: u64,
        wrapper: u64,
    ) -> Result<Option<u64>> {
        let mut leaving = None;
        for site in Site::readings(previous, address, call_size) {
            match self.oracle.resolve(&site)? {
                Some(Finding::Import(accepted)) => {
                    self.wrappers.push(wrapper - self.base);
                    return Ok(Some(self.accept(&site, accepted)));
                }
                // With a nop in front, a function that merely calls another
                // one looks the same.
                Some(Finding::Elsewhere(elsewhere)) if site.prefix != Prefix::Nop => {
                    leaving.get_or_insert((site.start, elsewhere));
                }
                _ => {}
            }
        }
        let Some((start, elsewhere)) = leaving else {
            return Ok(None);
        };
        let target_rva = elsewhere.target.wrapping_sub(self.base);
        self.unresolved.push(UnresolvedCall {
            rva: start - self.base,
            target_rva: Some(target_rva).filter(|&rva| rva < self.image.len() as u64),
        });
        let end = elsewhere.site_end - self.base;
        self.sites.push((start - self.base, end));
        return Ok(Some(end));
    }

    /// Adds the patch for a call site and returns the address behind it. In the
    /// last bytes of a section there can be no room for the new instruction.
    fn accept(&mut self, site: &Site, accepted: Accepted) -> u64 {
        let source = site.start;
        let length = accepted.length;
        let rva = source - self.base;
        let end = rva + length as u64;
        let Ok(patch_file_offset) = self.pe.file_offset(rva, length as u64) else {
            self.unresolved.push(UnresolvedCall {
                rva,
                target_rva: None,
            });
            return end;
        };
        let record = &self.oracle.records[accepted.record];
        let (mnemonic, loaded_register) = match accepted.stub {
            StubKind::Call => (Mnemonic::Call, None),
            StubKind::Jump => (Mnemonic::Jmp, None),
            StubKind::Load { register } => (Mnemonic::Mov, Some(register)),
        };
        let patch = Patch {
            instruction_va: source,
            instruction_size: length,
            mnemonic,
            patch_file_offset,
            old_bytes: clamped_slice(self.image, rva, length as u64).to_vec(),
            new_bytes: Vec::new(),
            kind: match record.slot_rva {
                Some(_) => PatchKind::EncodedWrapper,
                None => PatchKind::ApiWrapper {
                    emu_address: record.emu_address,
                },
            },
            module: record.module.clone(),
            symbol: record.symbol.clone(),
            loaded_register,
        };
        self.found.push((patch, site.assumed_byte(accepted.stub)));
        return end;
    }

    /// Remembers the target of a branch or the start of a function, if a
    /// site could cover it by assumption: a call behind a nop, or the byte
    /// behind a call.
    fn note_entry(&mut self, address: u64) {
        let byte_before = |distance: u64| {
            let rva = address.wrapping_sub(self.base).wrapping_sub(distance);
            return self.image.get(rva as usize);
        };
        if byte_before(1) == Some(&NOP) || byte_before(5) == Some(&CALL) {
            self.entries.insert(address);
        }
    }

    /// Takes over the patches of a section, except those that would destroy
    /// a place where code is entered.
    fn finish_section(&mut self) {
        let entries = std::mem::take(&mut self.entries);
        for (patch, assumed) in self.found.drain(..) {
            if assumed.is_none_or(|address| !entries.contains(&address)) {
                let start = patch.instruction_va - self.base;
                self.sites
                    .push((start, start + patch.instruction_size as u64));
                self.patches.push(patch);
            } else {
                self.unresolved.push(UnresolvedCall {
                    rva: patch.instruction_va - self.base,
                    target_rva: None,
                });
            }
        }
    }

    /// Looks for call sites between two addresses. The first one has to be
    /// the start of an instruction. Functions in the target ranges are taken
    /// for wrappers however they start.
    fn scan_code(
        &mut self,
        (start, end): (u64, u64),
        target_ranges: &[(u64, u64)],
    ) -> Result<()> {
        let image = self.image;
        let mut offset = start;
        let mut decoded_end = start;
        let mut previous = None;
        let mut instructions = None;
        while offset < end {
            if offset >= decoded_end {
                decoded_end = (offset + DECODE_WINDOW).min(end);
                let window = clamped_slice(image, offset, decoded_end + DECODE_OVERLAP - offset);
                instructions = Some(x86::decode_skipdata(
                    self.arch.bits,
                    window,
                    self.base + offset,
                )?);
            }
            let Some((address, size, decoded)) =
                instructions.as_mut().and_then(|iterator| iterator.next())
            else {
                break;
            };
            if let Some(instruction) = &decoded {
                self.note_entry(instruction.near_branch_target());
            }
            let mnemonic = decoded
                .as_ref()
                .map_or(Mnemonic::INVALID, Instruction::mnemonic);
            let rex = self.arch.bits == 64 && image.get(offset as usize) == Some(&bit64::REX_W);
            let call = x86::branch_at(image, self.base, offset as usize + usize::from(rex))
                .filter(|branch| branch.kind == BranchKind::Call)
                .filter(|branch| {
                    let target = branch.target;
                    return is_within(target_ranges, target)
                        || (is_within(&self.code_ranges, target)
                            && starts_with_push_or_pop(clamped_slice(
                                image,
                                target - self.base,
                                2,
                            )));
                });
            let resume = match call {
                Some(call) => {
                    let call_size = call.length as u64 + u64::from(rex);
                    self.resolve_candidate(previous, address, call_size, call.target)?
                }
                None => None,
            };
            if let Some(resume) = resume {
                offset = resume;
                decoded_end = resume;
                previous = None;
                continue;
            }
            previous = Some((address, size, mnemonic));
            offset += size as u64;
        }
        return Ok(());
    }
}

/// The addresses of a section that have data in the file.
fn file_range(section: &Section) -> (u64, u64) {
    let start = u64::from(section.virtual_address);
    let size = section.virtual_size.min(section.size_of_raw_data);
    return (start, start + u64::from(size));
}

/// The functions of a section that are listed for exception handling. Each
/// range reaches up to the next function if that is near, because functions
/// that do not use the stack are not listed.
fn listed_functions(pe: &Pe, image: &[u8], section: &Section) -> Result<Vec<(u64, u64)>> {
    if !pe.is_64() {
        return Ok(Vec::new());
    }
    let directory = pe.directory(IMAGE_DIRECTORY_ENTRY_EXCEPTION)?;
    let table = clamped_slice(
        image,
        directory.virtual_address.into(),
        directory.size.into(),
    );
    let (section_start, section_end) = file_range(section);
    let mut functions = Vec::new();
    for row in table.chunks_exact(RUNTIME_FUNCTION_SIZE) {
        let start = u64::from(read_u32(row, 0)?);
        let end = u64::from(read_u32(row, 4)?);
        let inside = section_start <= start && start < end && end <= section_end;
        if inside && end - start <= LARGEST_FUNCTION {
            functions.push((start, end));
        }
    }
    functions.sort_unstable();
    for index in 1..functions.len() {
        let next = functions[index].0;
        let end = &mut functions[index - 1].1;
        if next <= *end + LARGEST_GAP {
            *end = next;
        }
    }
    return Ok(functions);
}

/// The section with more than half of the addresses.
fn dominant_section(sections: &[&Section], addresses: &[u64]) -> Option<usize> {
    let counts: Vec<usize> = sections
        .iter()
        .map(|section| {
            let range = [virtual_range(0, section)];
            addresses
                .iter()
                .filter(|&&address| is_within(&range, address))
                .count()
        })
        .collect();
    let max = counts.iter().copied().max()?;
    if max * 2 <= counts.iter().sum::<usize>() {
        return None;
    }
    return counts.iter().position(|&count| count == max);
}

pub fn retarget_wrapper_patch(
    patch: &Patch,
    destinations: &Destinations,
    arch: &Arch,
) -> Result<Option<Patch>> {
    let destination = *destinations
        .get(&patch.symbol.key(&patch.module))
        .ok_or_else(|| error(format!("no import destination for {}", patch.module)))?;
    let Some(new_bytes) = (profile_of(arch).retarget)(patch, destination)? else {
        return Ok(None);
    };
    return Ok(Some(Patch {
        new_bytes,
        ..patch.clone()
    }));
}

/// Finds the call sites with a wrapper. The bytes of the new instructions are
/// still missing from the patches.
pub fn resolve_import_wrappers(
    pe: &Pe,
    image: &[u8],
    records: &[WrapperRecord],
    restored_ranges: &[(u64, u64)],
) -> Result<WrappedCalls> {
    if records.is_empty() {
        return Ok(WrappedCalls::default());
    }
    let base = pe.optional_header.image_base;
    let sections: Vec<&Section> = pe
        .sections
        .iter()
        .filter(|section| {
            let start = u64::from(section.virtual_address);
            section.is_executable()
                && restored_ranges
                    .iter()
                    .any(|&(left, right)| left <= start && start < right)
        })
        .collect();
    // The wrappers are next to their slots. Without that hint every section
    // may hold call sites as well as wrappers.
    let slots: Vec<u64> = records
        .iter()
        .filter_map(|record| record.slot_rva)
        .collect();
    let wrapper_section = dominant_section(&sections, &slots);
    let oracle = WrapperOracle::new(pe, image, records)?;
    let mut scan = Scan {
        pe,
        image,
        arch: oracle.arch,
        base,
        oracle,
        code_ranges: sections
            .iter()
            .map(|section| virtual_range(base, section))
            .collect(),
        found: Vec::new(),
        entries: HashSet::new(),
        patches: Vec::new(),
        wrappers: Vec::new(),
        unresolved: Vec::new(),
        sites: Vec::new(),
    };
    for (index, section) in sections.iter().enumerate() {
        let functions = listed_functions(pe, image, section)?;
        for &(start, _) in &functions {
            scan.note_entry(base + start);
        }
        if wrapper_section == Some(index) {
            // Most of this section is obfuscated code and data. Compiled
            // functions are listed, and decoding from their start keeps to
            // the real instructions.
            for &function in &functions {
                scan.scan_code(function, &[])?;
            }
            scan.finish_section();
            continue;
        }
        let target_ranges: Vec<(u64, u64)> = sections
            .iter()
            .enumerate()
            .filter(|&(other, _)| {
                other != index && wrapper_section.is_none_or(|wrapper| other == wrapper)
            })
            .map(|(_, other)| virtual_range(base, other))
            .collect();
        scan.scan_code(file_range(section), &target_ranges)?;
        scan.finish_section();
    }
    // Next to the wrappers there are parts of others, and some of these look
    // like a call that leads elsewhere.
    let packer = wrapper_section.or_else(|| dominant_section(&sections, &scan.wrappers));
    if let Some(index) = packer {
        let range = [virtual_range(0, sections[index])];
        scan.unresolved.retain(|call| !is_within(&range, call.rva));
    }
    scan.sites.sort_unstable();
    return Ok(WrappedCalls {
        patches: scan.patches,
        unresolved: scan.unresolved,
        sites: scan.sites,
    });
}

#[cfg(test)]
mod tests {
    use super::synthetic::{api, api_name, call, Image, CODE, DATA, PACKER};
    use super::*;
    use crate::arch::BIT64;

    const ARCHES: [&Arch; 2] = [&BIT64, &BIT32];
    const JUNK: &[u8] = &[0xC3];

    fn slot(number: u64) -> u64 {
        return PACKER + 0x1800 + number * 8;
    }

    /// An image with the addresses of some imports in slots of the packer.
    fn protected(arch: &'static Arch, count: u64) -> (Image, Vec<WrapperRecord>) {
        let mut image = Image::new(arch);
        let mut records = Vec::new();
        for number in 0..count {
            image.put_pointer(slot(number), api(arch, number));
            records.push(WrapperRecord {
                module: "library.dll".to_string(),
                symbol: api_name(number),
                slot_rva: Some(slot(number)),
                target: api(arch, number),
                emu_address: api(arch, number),
            });
        }
        return (image, records);
    }

    fn wrapped_calls(image: &Image, records: &[WrapperRecord]) -> WrappedCalls {
        let pe = image.pe();
        let memory = pe.memory_image().unwrap();
        return resolve_import_wrappers(&pe, &memory, records, &[(CODE, DATA)]).unwrap();
    }

    fn resolve(image: &Image, records: &[WrapperRecord]) -> Vec<Patch> {
        return wrapped_calls(image, records).patches;
    }

    fn unresolved(rva: u64, target_rva: Option<u64>) -> UnresolvedCall {
        return UnresolvedCall { rva, target_rva };
    }

    /// The same imports with nothing but their addresses known.
    fn by_address(records: &[WrapperRecord]) -> Vec<WrapperRecord> {
        let mut records = records.to_vec();
        for record in &mut records {
            record.slot_rva = None;
        }
        return records;
    }

    /// Where the patches are and what they are: address, size, kind, import.
    fn summary(image: &Image, patches: &[Patch]) -> Vec<(u64, usize, Mnemonic, Symbol)> {
        return patches
            .iter()
            .map(|patch| {
                let rva = patch.instruction_va - image.base;
                let symbol = patch.symbol.clone();
                (rva, patch.instruction_size, patch.mnemonic, symbol)
            })
            .collect();
    }

    #[test]
    fn wrapped_calls_and_jumps_are_found() {
        for arch in ARCHES {
            let (mut image, records) = protected(arch, 2);
            image.put(CODE, &[&call(CODE, PACKER), JUNK]);
            image.put(CODE + 0x20, &[&call(CODE + 0x20, PACKER + 0x40), JUNK]);
            image.put_call_wrapper(PACKER, slot(0));
            image.put_jump_wrapper(PACKER + 0x40, slot(1));
            let expected = [
                (CODE, 6, Mnemonic::Call, api_name(0)),
                (CODE + 0x20, 6, Mnemonic::Jmp, api_name(1)),
            ];
            assert_eq!(summary(&image, &resolve(&image, &records)), expected);
        }
    }

    #[test]
    fn a_call_in_the_last_bytes_of_a_section_does_not_end_the_search() {
        for arch in ARCHES {
            let (mut image, records) = protected(arch, 1);
            let last = PACKER - 5;
            for site in [CODE, last] {
                image.put(site, &[&call(site, PACKER + 0x40)]);
            }
            image.put_call_wrapper(PACKER + 0x40, slot(0));
            let calls = wrapped_calls(&image, &records);
            let expected = [(CODE, 6, Mnemonic::Call, api_name(0))];
            assert_eq!(summary(&image, &calls.patches), expected);
            assert_eq!(calls.unresolved, [unresolved(last, None)]);
        }
    }

    #[test]
    fn a_record_names_the_import_where_its_slot_was_read() {
        let (mut image, encoded) = protected(&BIT64, 1);
        let mut records = encoded.clone();
        records.extend(by_address(&encoded));
        records[1].symbol = api_name(7);
        // Two wrappers with the same import, one of them with its own slot.
        image.put_pointer(slot(5), api(&BIT64, 0));
        for (number, slot) in [slot(0), slot(5)].into_iter().enumerate() {
            let offset = number as u64 * 0x40;
            let site = CODE + offset;
            image.put(site, &[&call(site, PACKER + offset), JUNK]);
            image.put_call_wrapper(PACKER + offset, slot);
        }
        let expected = [
            (CODE, 6, Mnemonic::Call, api_name(0)),
            (CODE + 0x40, 6, Mnemonic::Call, api_name(7)),
        ];
        let patches = resolve(&image, &records);
        assert_eq!(summary(&image, &patches), expected);
        assert_eq!(patches[0].kind, PatchKind::EncodedWrapper);
        let emu_address = api(&BIT64, 0);
        assert_eq!(patches[1].kind, PatchKind::ApiWrapper { emu_address });
        assert_eq!(resolve(&image, &encoded).len(), 1);
    }

    #[test]
    fn wrappers_that_lead_elsewhere_are_reported() {
        for arch in ARCHES {
            let (mut image, records) = protected(arch, 1);
            // A function of the packer, and memory that does not exist.
            let function = PACKER + 0x700;
            image.put_pointer(slot(1), image.base + function);
            image.put_pointer(slot(2), 0x1_0000);
            // The junk byte is the start of `mov eax, imm32`, which would
            // hide the call behind it.
            let junk = [0xB8];
            let mut site = CODE;
            for number in [1, 2, 0] {
                let wrapper = PACKER + number * 0x40;
                image.put_call_wrapper(wrapper, slot(number));
                site = image.put(site, &[&call(site, wrapper), &junk]);
            }
            image.put_jump_wrapper(PACKER + 0x100, slot(1));
            image.put(site, &[&call(site, PACKER + 0x100), &junk]);
            let wrapped = wrapped_calls(&image, &records);
            let expected = [(CODE + 12, 6, Mnemonic::Call, api_name(0))];
            assert_eq!(summary(&image, &wrapped.patches), expected);
            assert_eq!(wrapped.unresolved, [
                unresolved(CODE, Some(function)),
                unresolved(CODE + 6, None),
                unresolved(CODE + 18, Some(function)),
            ]);
        }
    }

    #[test]
    fn ordinary_calls_are_not_reported() {
        let (mut image, records) = protected(&BIT64, 1);
        // The function calls another one, which returns to it at once with
        // everything unchanged.
        let (outer, inner) = (PACKER, PACKER + 0x40);
        image.put(outer, &[&call(outer, inner), &[0xC3]]);
        image.put(inner, &[&[0xC3]]);
        for (offset, front) in [(0, &[][..]), (0x20, &[0x90]), (0x40, &[0x50])] {
            let site = image.put(CODE + offset, &[front]);
            image.put(site, &[&call(site, outer)]);
        }
        let wrapped = wrapped_calls(&image, &records);
        assert!(wrapped.patches.is_empty());
        assert!(wrapped.unresolved.is_empty(), "{:x?}", wrapped.unresolved);
    }

    /// Puts one call in the packer section where nothing is listed, one into
    /// a listed function, and a jump behind that function.
    fn packer_code(arch: &'static Arch) -> (Image, Vec<WrapperRecord>) {
        let (mut image, records) = protected(arch, 3);
        let function = PACKER + 0x101;
        for (number, site) in [(0, PACKER), (1, function), (2, PACKER + 0x120)] {
            let wrapper = PACKER + 0x1000 + number * 0x40;
            image.put(site, &[&call(site, wrapper), JUNK]);
            if number == 2 {
                image.put_jump_wrapper(wrapper, slot(number));
            } else {
                image.put_call_wrapper(wrapper, slot(number));
            }
        }
        // The byte in front would swallow the first call of the function if
        // decoding did not start there.
        image.put(function - 1, &[&[0xB8]]);
        return (image, records);
    }

    #[test]
    fn listed_functions_of_the_packer_are_searched() {
        let (mut image, records) = packer_code(&BIT64);
        assert_eq!(resolve(&image, &records), []);
        let functions = [(PACKER + 0x140, PACKER + 0x148), (PACKER + 0x101, PACKER + 0x10A)];
        image.put_functions(&functions);
        let expected = [
            (PACKER + 0x101, 6, Mnemonic::Call, api_name(1)),
            (PACKER + 0x120, 6, Mnemonic::Jmp, api_name(2)),
        ];
        assert_eq!(summary(&image, &resolve(&image, &records)), expected);
        // Without a function close behind there is no reason to go on.
        image.put_functions(&functions[1..]);
        assert_eq!(summary(&image, &resolve(&image, &records)), expected[..1]);
    }

    #[test]
    fn code_of_the_packer_is_left_alone_in_32_bit_images() {
        let (mut image, records) = packer_code(&BIT32);
        image.put_functions(&[(PACKER, PACKER + 0x200)]);
        assert_eq!(resolve(&image, &records), []);
    }

    #[test]
    fn functions_of_the_packer_may_use_wrappers_in_the_program() {
        let (mut image, records) = protected(&BIT64, 1);
        image.put_functions(&[(PACKER, PACKER + 0x10)]);
        image.put(PACKER, &[&call(PACKER, CODE + 0x40), JUNK]);
        image.put_call_wrapper(CODE + 0x40, slot(0));
        // A part of another wrapper, which leads to a place in the packer.
        image.put_pointer(slot(1), image.base + PACKER + 0x700);
        image.put(PACKER + 8, &[&call(PACKER + 8, PACKER + 0x80), JUNK]);
        image.put_call_wrapper(PACKER + 0x80, slot(1));
        let wrapped = wrapped_calls(&image, &records);
        let expected = [(PACKER, 6, Mnemonic::Call, api_name(0))];
        assert_eq!(summary(&image, &wrapped.patches), expected);
        assert_eq!(wrapped.unresolved, []);
    }

    #[test]
    fn parts_of_wrappers_are_not_reported_without_slots_either() {
        let (mut image, records) = protected(&BIT64, 1);
        let function = PACKER + 0x700;
        image.put_pointer(slot(1), image.base + function);
        image.put(CODE, &[&call(CODE, PACKER), JUNK]);
        image.put_call_wrapper(PACKER, slot(0));
        image.put_call_wrapper(PACKER + 0x40, slot(1));
        for site in [CODE + 0x20, PACKER + 0x100] {
            image.put(site, &[&call(site, PACKER + 0x40), JUNK]);
        }
        let wrapped = wrapped_calls(&image, &by_address(&records));
        assert_eq!(wrapped.patches.len(), 1);
        let expected = [unresolved(CODE + 0x20, Some(function))];
        assert_eq!(wrapped.unresolved, expected);
    }

    #[test]
    fn a_jump_does_not_cover_the_start_of_a_function() {
        let (mut image, records) = protected(&BIT64, 1);
        image.put(CODE, &[&call(CODE, PACKER), JUNK]);
        image.put_jump_wrapper(PACKER, slot(0));
        assert_eq!(resolve(&image, &records).len(), 1);
        image.put_functions(&[(CODE + 5, CODE + 0x10)]);
        let wrapped = wrapped_calls(&image, &records);
        assert_eq!(wrapped.patches, []);
        assert_eq!(wrapped.unresolved, [unresolved(CODE, None)]);
    }

    #[test]
    fn slots_without_a_common_section_do_not_stop_the_search() {
        let (mut image, mut records) = protected(&BIT64, 2);
        let other = CODE + 0x800;
        image.put_pointer(other, api(&BIT64, 1));
        records[1].slot_rva = Some(other);
        for (number, slot) in [slot(0), other].into_iter().enumerate() {
            let offset = number as u64 * 0x40;
            let site = CODE + offset;
            image.put(site, &[&call(site, PACKER + offset), JUNK]);
            image.put_call_wrapper(PACKER + offset, slot);
        }
        assert_eq!(resolve(&image, &records).len(), 2);
    }

    #[test]
    fn thunks_are_patched_where_they_start() {
        // Import thunks of gcc: a jump and two bytes to align the next one.
        for (arch, padding) in ARCHES.into_iter().zip([&[0x90, 0x90], &[0x66, 0x90]]) {
            let (mut image, records) = protected(arch, 3);
            let mut thunk = CODE;
            let mut expected = Vec::new();
            for number in 0..3 {
                let wrapper = PACKER + number * 0x40;
                image.put_jump_wrapper(wrapper, slot(number));
                expected.push((thunk, 6, Mnemonic::Jmp, api_name(number)));
                thunk = image.put(thunk, &[&call(thunk, wrapper), JUNK, padding]);
            }
            assert_eq!(summary(&image, &resolve(&image, &records)), expected);
        }
    }

    #[test]
    fn a_nop_is_only_replaced_where_no_branch_skips_it() {
        // xor eax, eax in front of the nop, or a jump to the call behind it.
        for (front, found) in [([0x31, 0xC0], true), ([0x74, 0x01], false)] {
            let (mut image, records) = protected(&BIT64, 1);
            let nop = image.put(CODE, &[&front]);
            image.put(nop, &[&[0x90], &call(nop + 1, PACKER)]);
            image.put(PACKER, &[&image.jump_through(PACKER, slot(0))]);
            let expected = [(nop, 6, Mnemonic::Call, api_name(0))];
            assert_eq!(
                summary(&image, &resolve(&image, &by_address(&records))),
                expected[..usize::from(found)]
            );
        }
    }

    #[test]
    fn a_jump_does_not_cover_a_byte_that_is_a_branch_target() {
        for (branch, found) in [([0x31, 0xC0], true), ([0x74, 0xF7], false)] {
            let (mut image, records) = protected(&BIT64, 1);
            let end = image.put(CODE, &[&call(CODE, PACKER), JUNK, &[0x90; 6]]);
            image.put(end, &[&branch]);
            image.put_jump_wrapper(PACKER, slot(0));
            let expected = [(CODE, 6, Mnemonic::Jmp, api_name(0))];
            let wrapped = wrapped_calls(&image, &records);
            assert_eq!(
                summary(&image, &wrapped.patches),
                expected[..usize::from(found)]
            );
            let left = [unresolved(CODE, None)];
            assert_eq!(wrapped.unresolved, left[usize::from(found)..]);
        }
    }

    #[test]
    fn only_the_number_of_instructions_ends_a_long_wrapper() {
        for (rounds, found) in [(1500u32, 1), (2500, 0)] {
            let (mut image, records) = protected(&BIT64, 1);
            image.put(CODE, &[&call(CODE, PACKER), JUNK]);
            // push rax; pushfq; mov eax, rounds; dec eax; jne; popfq; pop rax
            let count = [&[0xB8][..], &rounds.to_le_bytes()].concat();
            let repeat = [0xFF, 0xC8, 0x75, 0xFC];
            let end = image.put(PACKER, &[&[0x50, 0x9C], &count, &repeat, &[0x9D, 0x58]]);
            image.put_call_wrapper(end, slot(0));
            assert_eq!(resolve(&image, &records).len(), found);
        }
    }

    #[test]
    fn a_register_load_needs_the_length_of_its_instruction() {
        let nop = [0x90];
        let two_junk_bytes = [0xC3, 0xC3];
        // mov rax, [rsp]; lea rax, [rax + 2]; mov [rsp], rax
        let skip_two = [
            0x48, 0x8B, 0x04, 0x24, 0x48, 0x8D, 0x40, 0x02, 0x48, 0x89, 0x04, 0x24,
        ];
        let (mut image, records) = protected(&BIT64, 1);
        image.put(CODE, &[&nop, &call(CODE + 1, PACKER)]);
        image.put(PACKER, &[&image.load(PACKER, slot(0)), &[0xC3]]);
        let second = CODE + 0x20;
        image.put(second, &[&call(second, PACKER + 0x40), &two_junk_bytes]);
        let end = image.put(PACKER + 0x40, &[&skip_two]);
        image.put(end, &[&image.load(end, slot(0)), &[0xC3]]);
        let expected = [(second, 7, Mnemonic::Mov, api_name(0))];
        assert_eq!(summary(&image, &resolve(&image, &records)), expected);
    }

    #[test]
    fn only_the_accumulator_has_a_short_load_in_32_bit_code() {
        let (mut image, records) = protected(&BIT32, 1);
        image.put(CODE, &[&call(CODE, PACKER)]);
        image.put(PACKER, &[&image.load(PACKER, slot(0)), &[0xC3]]);
        image.put(CODE + 0x20, &[&call(CODE + 0x20, PACKER + 0x40)]);
        // mov ecx, [slot]; ret
        let address = ((image.base + slot(0)) as u32).to_le_bytes();
        image.put(PACKER + 0x40, &[&[0x8B, 0x0D], &address, &[0xC3]]);
        let expected = [(CODE, 5, Mnemonic::Mov, api_name(0))];
        assert_eq!(summary(&image, &resolve(&image, &records)), expected);
    }

    #[test]
    fn a_probe_does_not_see_what_another_one_left_on_the_stack() {
        const MARKER: [u8; 4] = 0x1234_5678u32.to_le_bytes();
        let (mut image, records) = protected(&BIT64, 2);
        image.put(CODE, &[&call(CODE, PACKER), JUNK]);
        image.put(CODE + 0x20, &[&call(CODE + 0x20, PACKER + 0x80), JUNK]);
        // Both save the flags. Then the first wrapper stores a marker far
        // below the stack pointer, and the second one runs into a breakpoint
        // when it finds the marker there.
        let place = (-0x5000i32).to_le_bytes();
        let store = [&[0xC7, 0x84, 0x24][..], &place, &MARKER].concat();
        let end = image.put(PACKER, &[&[0x9C], &store, &[0x9D]]);
        image.put_call_wrapper(end, slot(0));
        let compare = [&[0x81, 0xBC, 0x24][..], &place, &MARKER].concat();
        let skip_breakpoint = [0x75, 0x01, 0xCC];
        let parts: [&[u8]; 4] = [&[0x9C], &compare, &skip_breakpoint, &[0x9D]];
        let end = image.put(PACKER + 0x80, &parts);
        image.put_call_wrapper(end, slot(1));
        assert_eq!(resolve(&image, &records).len(), 2);
    }
}
