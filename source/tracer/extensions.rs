use iced_x86::{CodeSize, Instruction, Mnemonic, OpKind};
use x86rc_emu::{Error, Register};

use crate::arch::{GPR64, XMM};
use crate::tracer::writes::record_host_write;
use crate::tracer::{read_register, Engine, Platform};
use crate::vector::{self, Rounding};
use crate::windows::bit32::wow64::is_flat;
use crate::x86::{decode, WOW64_CODE_SELECTOR};

const CARRY: u64 = 0x1;
const PARITY: u64 = 0x4;
const ADJUST: u64 = 0x10;
const ZERO: u64 = 0x40;
const SIGN: u64 = 0x80;
const OVERFLOW: u64 = 0x800;
const STATUS: u64 = CARRY | PARITY | ADJUST | ZERO | SIGN | OVERFLOW;

/// The x87 control word a thread starts with, and the one `fninit` loads.
pub const FLOAT_CONTROL: u64 = 0x27F;
const FLOAT_CONTROL_RESET: u64 = 0x37F;

/// The x87 and SSE state, which leaves AVX out.
const ENABLED_STATE: u64 = 3;

const LOW_HALF: u128 = u64::MAX as u128;

#[derive(Clone, Copy, PartialEq)]
enum Place {
    Vector(Register),
    General(Register),
    Memory(u64),
    Immediate(u64),
}

#[derive(Clone, Copy)]
struct Operand {
    place: Place,
    size: usize,
}

impl Operand {
    fn bits(&self) -> u32 {
        return self.size as u32 * 8;
    }

    fn is_vector(&self) -> bool {
        return matches!(self.place, Place::Vector(_));
    }

    fn load(&self, uc: &Engine) -> Result<u128, Error> {
        let mut bytes = [0u8; 16];
        match self.place {
            Place::Vector(register) => bytes.copy_from_slice(&uc.reg_read_long(register)?),
            Place::General(register) => {
                let value = uc.reg_read(register)?.to_le_bytes();
                bytes[..self.size].copy_from_slice(&value[..self.size]);
            }
            Place::Memory(address) => uc.mem_read(address, &mut bytes[..self.size])?,
            Place::Immediate(value) => return Ok(value.into()),
        }
        return Ok(u128::from_le_bytes(bytes));
    }

    fn store(&self, uc: &mut Engine, value: u128) -> Result<(), Error> {
        return match self.place {
            Place::Vector(register) => uc.reg_write_long(register, &value.to_le_bytes()),
            Place::General(register) => {
                let kept = if self.size == 2 {
                    uc.reg_read(register)? & !0xFFFF
                } else {
                    0
                };
                let mask = u64::MAX >> (64 - self.bits());
                uc.reg_write(register, kept | value as u64 & mask)
            }
            Place::Memory(address) => {
                let bytes = &value.to_le_bytes()[..self.size];
                uc.mem_write(address, bytes)?;
                record_host_write(uc, address, bytes);
                Ok(())
            }
            Place::Immediate(_) => Err(Error::InvalidArgument),
        };
    }
}

fn register_value(uc: &Engine, register: iced_x86::Register) -> Option<u64> {
    let read = |register: Register| Some(read_register(uc, register));
    return match register {
        iced_x86::Register::FS => read(Register::FsBase),
        iced_x86::Register::GS => read(Register::GsBase),
        _ if register.is_segment_register() => Some(0),
        _ if register.is_gpr() => read(*GPR64.get(register.number())?),
        _ => None,
    };
}

fn operand(uc: &Engine, instruction: &Instruction, index: u32) -> Option<Operand> {
    return match instruction.op_kind(index) {
        OpKind::Register => {
            let register = instruction.op_register(index);
            let place = if register.is_xmm() {
                Place::Vector(*XMM.get(register.number())?)
            } else if register.is_gpr() && register.size() > 1 {
                Place::General(*GPR64.get(register.number())?)
            } else {
                return None;
            };
            Some(Operand {
                place,
                size: register.size(),
            })
        }
        OpKind::Memory => {
            // A few instructions that are not handled here read more than this.
            let size = instruction.memory_size().size();
            if size > size_of::<u128>() {
                return None;
            }
            let address = instruction
                .virtual_address(index, 0, |register, _, _| register_value(uc, register))?;
            Some(Operand {
                place: Place::Memory(address),
                size,
            })
        }
        _ => Some(Operand {
            place: Place::Immediate(instruction.try_immediate(index).ok()?),
            size: 1,
        }),
    };
}

fn set_status(uc: &mut Engine, status: u64) -> Result<(), Error> {
    let flags = uc.reg_read(Register::Eflags)?;
    return uc.reg_write(Register::Eflags, flags & !STATUS | status);
}

fn flag(set: bool, flag: u64) -> u64 {
    return if set { flag } else { 0 };
}

/// Moves between registers and memory that keep or clear part of a register.
fn transfer(
    uc: &mut Engine,
    mnemonic: Mnemonic,
    target: Operand,
    source: Operand,
) -> Result<bool, Error> {
    let value = source.load(uc)?;
    let into_vector = target.is_vector();
    let kept = if into_vector { target.load(uc)? } else { 0 };
    let result = match mnemonic {
        Mnemonic::Movaps
        | Mnemonic::Movups
        | Mnemonic::Movapd
        | Mnemonic::Movupd
        | Mnemonic::Movdqa
        | Mnemonic::Movdqu
        | Mnemonic::Movntdq
        | Mnemonic::Movntps
        | Mnemonic::Movntpd
        | Mnemonic::Movnti => value,
        // Between registers only the low lane moves. A load clears the rest.
        Mnemonic::Movss if into_vector && source.is_vector() => {
            kept & !0xFFFF_FFFF | value & 0xFFFF_FFFF
        }
        Mnemonic::Movsd if into_vector && source.is_vector() => kept & !LOW_HALF | value & LOW_HALF,
        Mnemonic::Movss | Mnemonic::Movsd => value,
        Mnemonic::Movd => value & 0xFFFF_FFFF,
        Mnemonic::Movq => value & LOW_HALF,
        Mnemonic::Movlps | Mnemonic::Movlpd if into_vector => kept & !LOW_HALF | value,
        Mnemonic::Movlps | Mnemonic::Movlpd => value,
        Mnemonic::Movhps | Mnemonic::Movhpd if into_vector => kept & LOW_HALF | value << 64,
        Mnemonic::Movhps | Mnemonic::Movhpd => value >> 64,
        Mnemonic::Movlhps => kept & LOW_HALF | value << 64,
        Mnemonic::Movhlps => kept & !LOW_HALF | value >> 64,
        Mnemonic::Pmovmskb => vector::sign_mask(value, 8).into(),
        Mnemonic::Movmskps => vector::sign_mask(value, 32).into(),
        Mnemonic::Movmskpd => vector::sign_mask(value, 64).into(),
        _ => return Ok(false),
    };
    target.store(uc, result)?;
    return Ok(true);
}

fn convert(
    uc: &mut Engine,
    mnemonic: Mnemonic,
    target: Operand,
    source: Operand,
    rounding: Rounding,
) -> Result<bool, Error> {
    let value = source.load(uc)?;
    let integer = |bits: u32, rounding: Rounding| {
        u128::from(vector::to_integer(value, bits, target.bits(), rounding))
    };
    let result = match mnemonic {
        Mnemonic::Cvtss2si => integer(32, rounding),
        Mnemonic::Cvtsd2si => integer(64, rounding),
        Mnemonic::Cvttss2si => integer(32, Rounding::Truncate),
        Mnemonic::Cvttsd2si => integer(64, Rounding::Truncate),
        Mnemonic::Cvtsi2ss => {
            vector::from_integer(target.load(uc)?, value as u64, source.bits(), 32)
        }
        Mnemonic::Cvtsi2sd => {
            vector::from_integer(target.load(uc)?, value as u64, source.bits(), 64)
        }
        _ => return Ok(false),
    };
    target.store(uc, result)?;
    return Ok(true);
}

fn compare(
    uc: &mut Engine,
    mnemonic: Mnemonic,
    left: Operand,
    right: Operand,
) -> Result<bool, Error> {
    let bits = match mnemonic {
        Mnemonic::Comiss | Mnemonic::Ucomiss => 32,
        Mnemonic::Comisd | Mnemonic::Ucomisd => 64,
        _ => return Ok(false),
    };
    let (zero, parity, carry) = vector::order(left.load(uc)?, right.load(uc)?, bits);
    set_status(
        uc,
        flag(zero, ZERO) | flag(parity, PARITY) | flag(carry, CARRY),
    )?;
    return Ok(true);
}

fn count_bits(
    uc: &mut Engine,
    mnemonic: Mnemonic,
    target: Operand,
    source: Operand,
) -> Result<bool, Error> {
    let value = source.load(uc)? as u64;
    let unused = 64u32.saturating_sub(source.bits());
    let (result, status) = match mnemonic {
        Mnemonic::Popcnt => (value.count_ones(), flag(value == 0, ZERO)),
        Mnemonic::Tzcnt => {
            let count = value.trailing_zeros().min(source.bits());
            (count, flag(value == 0, CARRY) | flag(count == 0, ZERO))
        }
        Mnemonic::Lzcnt => {
            let count = value.leading_zeros() - unused;
            (count, flag(value == 0, CARRY) | flag(count == 0, ZERO))
        }
        Mnemonic::Movbe => {
            target.store(uc, (value.swap_bytes() >> unused).into())?;
            return Ok(true);
        }
        _ => return Ok(false),
    };
    target.store(uc, result.into())?;
    set_status(uc, status)?;
    return Ok(true);
}

/// `cmpxchg8b` and `cmpxchg16b` on the halves in dx:ax and cx:bx.
fn compare_exchange(uc: &mut Engine, target: Operand) -> Result<(), Error> {
    let half = Operand {
        place: Place::Immediate(0),
        size: target.size / 2,
    };
    let general = |register: Register| Operand {
        place: Place::General(register),
        ..half
    };
    let pair = |uc: &Engine, high: Register, low: Register| -> Result<u128, Error> {
        return Ok(general(high).load(uc)? << half.bits() | general(low).load(uc)?);
    };
    let current = target.load(uc)?;
    let equal = current == pair(uc, Register::Rdx, Register::Rax)?;
    if equal {
        let replacement = pair(uc, Register::Rcx, Register::Rbx)?;
        target.store(uc, replacement)?;
    } else {
        general(Register::Rax).store(uc, current)?;
        general(Register::Rdx).store(uc, current >> half.bits())?;
    }
    let flags = uc.reg_read(Register::Eflags)?;
    return uc.reg_write(Register::Eflags, flags & !ZERO | flag(equal, ZERO));
}

fn segment(register: iced_x86::Register) -> Option<Register> {
    return Some(match register {
        iced_x86::Register::ES => Register::Es,
        iced_x86::Register::CS => Register::Cs,
        iced_x86::Register::SS => Register::Ss,
        iced_x86::Register::DS => Register::Ds,
        iced_x86::Register::FS => Register::Fs,
        iced_x86::Register::GS => Register::Gs,
        _ => return None,
    });
}

/// `push` and `pop` of a segment register. A push fills the rest of the slot
/// with zeroes.
fn segment_transfer(
    uc: &mut Engine,
    instruction: &Instruction,
    register: Register,
) -> Result<bool, Error> {
    let mask = match instruction.code_size() {
        CodeSize::Code64 => u64::MAX,
        _ => u32::MAX.into(),
    };
    let change = instruction.stack_pointer_increment();
    let stack = uc.reg_read(Register::Rsp)? & mask;
    let moved = stack.wrapping_add_signed(change.into()) & mask;
    let slot = |address: u64, size: u32| Operand {
        place: Place::Memory(address),
        size: size as usize,
    };
    match instruction.mnemonic() {
        Mnemonic::Push => {
            let selector = uc.reg_read(register)?;
            slot(moved, change.unsigned_abs()).store(uc, selector.into())?;
        }
        Mnemonic::Pop => {
            let selector = slot(stack, 2).load(uc)? as u64;
            // In a process that can run 64-bit code the emulator only loads
            // the base of fs and gs for its host. The others have to be at
            // zero before and after.
            let flat = is_flat(uc.reg_read(register)?) && is_flat(selector);
            if !flat && !matches!(register, Register::Fs | Register::Gs) {
                return Ok(false);
            }
            uc.reg_write(register, selector)?;
        }
        _ => return Ok(false),
    }
    uc.reg_write(Register::Rsp, moved)?;
    return Ok(true);
}

/// The control registers a runtime sets up before `main`. The x87 stack
/// itself is not there, so its arithmetic stays unsupported.
fn control(uc: &mut Engine, mnemonic: Mnemonic, operand: Option<Operand>) -> Result<bool, Error> {
    match (mnemonic, operand) {
        (Mnemonic::Stmxcsr, Some(target)) => {
            let value = uc.reg_read(Register::Mxcsr)?;
            target.store(uc, value.into())?;
        }
        (Mnemonic::Ldmxcsr, Some(source)) => {
            let value = source.load(uc)? as u64;
            uc.reg_write(Register::Mxcsr, value)?;
        }
        (Mnemonic::Fnstcw, Some(target)) => {
            let value = uc.data().process.float_control;
            target.store(uc, value.into())?;
        }
        (Mnemonic::Fldcw, Some(source)) => {
            uc.data_mut().process.float_control = source.load(uc)? as u64;
        }
        (Mnemonic::Fnstsw, Some(target)) => target.store(uc, 0)?,
        (Mnemonic::Fninit, None) => uc.data_mut().process.float_control = FLOAT_CONTROL_RESET,
        (Mnemonic::Fnclex | Mnemonic::Wait | Mnemonic::Emms, None) => {}
        (Mnemonic::Xgetbv, None) => {
            uc.reg_write(Register::Rax, ENABLED_STATE)?;
            uc.reg_write(Register::Rdx, 0)?;
        }
        (Mnemonic::Cmpxchg8b | Mnemonic::Cmpxchg16b, Some(target)) => compare_exchange(uc, target)?,
        _ => return Ok(false),
    }
    return Ok(true);
}

fn run(uc: &mut Engine, instruction: &Instruction) -> Result<bool, Error> {
    if let Some(register) = segment(instruction.op0_register()) {
        return segment_transfer(uc, instruction, register);
    }
    let mnemonic = instruction.mnemonic();
    let count = instruction.op_count();
    let mut operands = [None; 3];
    if count as usize > operands.len() {
        return Ok(false);
    }
    for index in 0..count {
        let Some(operand) = operand(uc, instruction, index) else {
            return Ok(false);
        };
        operands[index as usize] = Some(operand);
    }
    let rounding = Rounding::from_control(uc.reg_read(Register::Mxcsr)?);
    let (target, source, result) = match operands {
        [Some(target), Some(source), None] => {
            if transfer(uc, mnemonic, target, source)?
                || convert(uc, mnemonic, target, source, rounding)?
                || compare(uc, mnemonic, target, source)?
                || count_bits(uc, mnemonic, target, source)?
            {
                return Ok(true);
            }
            let (left, right) = (target.load(uc)?, source.load(uc)?);
            let shifted = vector::shift(mnemonic, left, right as u64);
            let combined = shifted.or_else(|| vector::combine(mnemonic, left, right, rounding));
            (target, source, combined)
        }
        [Some(target), Some(source), Some(Operand {
            place: Place::Immediate(selector),
            ..
        })] => {
            let (left, right) = (target.load(uc)?, source.load(uc)?);
            let selected = vector::select(mnemonic, left, right, selector as u8);
            (target, source, selected)
        }
        [operand, None, None] => return control(uc, mnemonic, operand),
        _ => return Ok(false),
    };
    let writable = target.is_vector() || mnemonic == Mnemonic::Pextrw;
    let Some(result) = result.filter(|_| writable && source.size != 0) else {
        return Ok(false);
    };
    target.store(uc, result)?;
    return Ok(true);
}

/// Runs the instructions the emulator leaves to its host: SSE2, which every
/// 64-bit compiler emits, the integer extensions `cpuid` announces, and
/// segment registers on the stack.
pub fn execute(uc: &mut Engine, address: u64, length: u32) -> Result<bool, Error> {
    let code = uc.mem_read_as_vec(address, length as usize)?;
    let bits = match uc.data().platform {
        Platform::Bit32(_) if read_register(uc, Register::Cs) != WOW64_CODE_SELECTOR => 32,
        _ => 64,
    };
    return match decode(bits, &code, address) {
        Some(instruction) => run(uc, &instruction),
        None => Ok(false),
    };
}

#[cfg(all(test, windows, target_arch = "x86_64"))]
mod tests {
    use std::ffi::c_void;

    use iced_x86::{Code, Encoder, MemoryOperand, Register as Operand};
    use x86rc_emu::Permission;

    use super::*;
    use crate::arch::{BIT32, BIT64};
    use crate::guest::read_u32;
    use crate::report::EventKind;
    use crate::testing;
    use crate::tracer::testing::{in_long_mode, process, run, DATA, IMAGE, LEAVE, MODES, OUTSIDE};

    const CODE: u64 = 0x10_0000;
    const STATE: u64 = 0x20_0000;
    const ROUNDS: usize = 200;

    #[link(name = "kernel32")]
    extern "system" {
        fn VirtualAlloc(address: *mut c_void, size: usize, kind: u32, access: u32) -> *mut c_void;
        fn VirtualFree(address: *mut c_void, size: usize, kind: u32) -> i32;
    }

    /// What the code under test starts from and leaves behind.
    #[repr(C)]
    #[derive(Clone, Copy, Debug, PartialEq)]
    struct State {
        vectors: [u128; 2],
        memory: u128,
        general: [u64; 4],
        flags: u64,
        control: u64,
    }

    struct Random(u64);

    impl Random {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            return self.0;
        }

        /// Random bits, or values where instructions change behaviour.
        fn lane(&mut self) -> u64 {
            let singles = [
                0f32,
                -0.0,
                1.0,
                1.5,
                2.5,
                -7.5,
                3e9,
                -3e9,
                f32::INFINITY,
                1e-40,
            ];
            let doubles = [
                0f64,
                -0.0,
                1.0,
                0.5,
                2.5,
                -1.5,
                3e9,
                1e19,
                f64::NEG_INFINITY,
                -2147483648.0,
            ];
            let pick = self.next() as usize;
            return match self.next() % 6 {
                0 => {
                    let low = singles[pick % 10].to_bits();
                    let high = singles[pick / 10 % 10].to_bits();
                    u64::from(low) | u64::from(high) << 32
                }
                1 => doubles[pick % 10].to_bits(),
                2 => pick as u64 % 40,
                3 => [0, u64::MAX, 0x8080_8080_8080_8080, 0x7FFF_8000_FFFF_0001][pick % 4],
                _ => pick as u64,
            };
        }

        fn wide(&mut self) -> u128 {
            return u128::from(self.lane()) << 64 | u128::from(self.lane());
        }
    }

    /// Loads the state rcx points at, runs `instruction` and stores it again.
    fn program(instruction: &Instruction) -> Vec<u8> {
        #[rustfmt::skip]
        let mut code = vec![
            0x53, // push rbx
            0x56, // push rsi
            0x48, 0x89, 0xCE, // mov rsi, rcx
            0x0F, 0xAE, 0x56, 0x58, // ldmxcsr [rsi+58h]
            0x0F, 0x10, 0x06, // movups xmm0, [rsi]
            0x0F, 0x10, 0x4E, 0x10, // movups xmm1, [rsi+10h]
            0x48, 0x8B, 0x46, 0x30, // mov rax, [rsi+30h]
            0x48, 0x8B, 0x4E, 0x38, // mov rcx, [rsi+38h]
            0x48, 0x8B, 0x56, 0x40, // mov rdx, [rsi+40h]
            0x48, 0x8B, 0x5E, 0x48, // mov rbx, [rsi+48h]
            0xFF, 0x76, 0x50, // push [rsi+50h]
            0x9D, // popfq
        ];
        let mut encoder = Encoder::new(64);
        encoder.encode(instruction, 0).unwrap();
        code.extend(encoder.take_buffer());
        #[rustfmt::skip]
        code.extend([
            0x9C, // pushfq
            0x8F, 0x46, 0x50, // pop [rsi+50h]
            0x0F, 0x11, 0x06, // movups [rsi], xmm0
            0x0F, 0x11, 0x4E, 0x10, // movups [rsi+10h], xmm1
            0x48, 0x89, 0x46, 0x30, // mov [rsi+30h], rax
            0x48, 0x89, 0x4E, 0x38, // mov [rsi+38h], rcx
            0x48, 0x89, 0x56, 0x40, // mov [rsi+40h], rdx
            0x48, 0x89, 0x5E, 0x48, // mov [rsi+48h], rbx
            0x5E, // pop rsi
            0x5B, // pop rbx
            0xC3, // ret
        ]);
        return code;
    }

    /// The program in memory the processor can run it from.
    struct Native(*mut c_void);

    impl Native {
        fn new(code: &[u8]) -> Native {
            unsafe {
                let page = VirtualAlloc(std::ptr::null_mut(), 0x1000, 0x3000, 0x40);
                assert!(!page.is_null());
                let target: *mut u8 = page.cast();
                target.copy_from_nonoverlapping(code.as_ptr(), code.len());
                return Native(page);
            }
        }

        fn run(&self, state: &mut State) {
            unsafe {
                let run: extern "win64" fn(*mut State) = std::mem::transmute(self.0);
                run(state);
            }
        }
    }

    impl Drop for Native {
        fn drop(&mut self) {
            unsafe { VirtualFree(self.0, 0, 0x8000) };
        }
    }

    fn on_emulator(uc: &mut Engine, end: u64, state: &mut State) {
        let size = std::mem::size_of::<State>();
        let bytes = unsafe { std::slice::from_raw_parts_mut((state as *mut State).cast(), size) };
        uc.mem_write(STATE, bytes).unwrap();
        uc.reg_write(Register::Rcx, STATE).unwrap();
        uc.emu_start(CODE, Some(end), None, None).unwrap();
        uc.mem_read(STATE, bytes).unwrap();
    }

    /// Runs `instruction` on both with the same input, ignoring the flags
    /// outside `flags`, which the processor leaves undefined.
    fn compare(uc: &mut Engine, random: &mut Random, instruction: &Instruction, flags: u64) {
        let code = program(instruction);
        let native = Native::new(&code);
        uc.mem_write(CODE, &code).unwrap();
        // Arithmetic always rounds to nearest, conversions as they are told.
        let converts = matches!(
            instruction.mnemonic(),
            Mnemonic::Cvtss2si | Mnemonic::Cvtsd2si | Mnemonic::Cvtps2dq | Mnemonic::Cvtpd2dq
        );
        for round in 0..ROUNDS {
            let rounding = if converts { random.next() & 3 } else { 0 };
            let mut start = State {
                vectors: [random.wide(), random.wide()],
                memory: random.wide(),
                general: [random.lane(), random.lane(), random.lane(), random.lane()],
                flags: 0x202 | random.next() & STATUS,
                control: 0x1F80 | rounding << 13,
            };
            if round % 2 == 0 {
                // Lets a compare exchange find what it expects.
                start.memory = u128::from(start.general[2]) << 64 | u128::from(start.general[0]);
            }
            let (mut expected, mut actual) = (start, start);
            native.run(&mut expected);
            on_emulator(uc, CODE + code.len() as u64 - 1, &mut actual);
            expected.flags &= flags;
            actual.flags &= flags;
            assert_eq!(
                expected,
                actual,
                "{:?} from {:x?}",
                instruction.code(),
                start
            );
        }
    }

    fn machine() -> Engine {
        let mut uc = testing::engine(&BIT64);
        uc.mem_map(CODE, 0x1000, Permission::ALL).unwrap();
        uc.mem_map(STATE, 0x1000, Permission::ALL).unwrap();
        uc.add_unsupported_hook(execute);
        return uc;
    }

    fn source() -> MemoryOperand {
        return MemoryOperand::with_base_displ(Operand::RSI, 0x20);
    }

    #[test]
    fn vector_operations_match_the_processor() {
        #[rustfmt::skip]
        let codes = [
            Code::Movaps_xmm_xmmm128, Code::Movups_xmm_xmmm128, Code::Movapd_xmm_xmmm128,
            Code::Movupd_xmm_xmmm128, Code::Movdqa_xmm_xmmm128, Code::Movdqu_xmm_xmmm128,
            Code::Movss_xmm_xmmm32, Code::Movsd_xmm_xmmm64, Code::Movq_xmm_xmmm64,
            Code::Pand_xmm_xmmm128, Code::Andps_xmm_xmmm128, Code::Andpd_xmm_xmmm128,
            Code::Pandn_xmm_xmmm128, Code::Andnps_xmm_xmmm128, Code::Andnpd_xmm_xmmm128,
            Code::Por_xmm_xmmm128, Code::Orps_xmm_xmmm128, Code::Orpd_xmm_xmmm128,
            Code::Pxor_xmm_xmmm128, Code::Xorps_xmm_xmmm128, Code::Xorpd_xmm_xmmm128,
            Code::Paddb_xmm_xmmm128, Code::Paddw_xmm_xmmm128, Code::Paddd_xmm_xmmm128,
            Code::Paddq_xmm_xmmm128, Code::Psubb_xmm_xmmm128, Code::Psubw_xmm_xmmm128,
            Code::Psubd_xmm_xmmm128, Code::Psubq_xmm_xmmm128, Code::Paddusb_xmm_xmmm128,
            Code::Paddusw_xmm_xmmm128, Code::Psubusb_xmm_xmmm128, Code::Psubusw_xmm_xmmm128,
            Code::Paddsb_xmm_xmmm128, Code::Paddsw_xmm_xmmm128, Code::Psubsb_xmm_xmmm128,
            Code::Psubsw_xmm_xmmm128, Code::Pmullw_xmm_xmmm128, Code::Pmulhuw_xmm_xmmm128,
            Code::Pmulhw_xmm_xmmm128, Code::Pmuludq_xmm_xmmm128, Code::Pmaddwd_xmm_xmmm128,
            Code::Psadbw_xmm_xmmm128, Code::Pavgb_xmm_xmmm128, Code::Pavgw_xmm_xmmm128,
            Code::Pminub_xmm_xmmm128, Code::Pmaxub_xmm_xmmm128, Code::Pminsw_xmm_xmmm128,
            Code::Pmaxsw_xmm_xmmm128, Code::Pcmpeqb_xmm_xmmm128, Code::Pcmpeqw_xmm_xmmm128,
            Code::Pcmpeqd_xmm_xmmm128, Code::Pcmpgtb_xmm_xmmm128, Code::Pcmpgtw_xmm_xmmm128,
            Code::Pcmpgtd_xmm_xmmm128, Code::Punpcklbw_xmm_xmmm128, Code::Punpcklwd_xmm_xmmm128,
            Code::Punpckldq_xmm_xmmm128, Code::Punpcklqdq_xmm_xmmm128, Code::Punpckhbw_xmm_xmmm128,
            Code::Punpckhwd_xmm_xmmm128, Code::Punpckhdq_xmm_xmmm128, Code::Punpckhqdq_xmm_xmmm128,
            Code::Unpcklps_xmm_xmmm128, Code::Unpcklpd_xmm_xmmm128, Code::Unpckhps_xmm_xmmm128,
            Code::Unpckhpd_xmm_xmmm128, Code::Packsswb_xmm_xmmm128, Code::Packssdw_xmm_xmmm128,
            Code::Packuswb_xmm_xmmm128, Code::Psllw_xmm_xmmm128, Code::Pslld_xmm_xmmm128,
            Code::Psllq_xmm_xmmm128, Code::Psrlw_xmm_xmmm128, Code::Psrld_xmm_xmmm128,
            Code::Psrlq_xmm_xmmm128, Code::Psraw_xmm_xmmm128, Code::Psrad_xmm_xmmm128,
            Code::Addss_xmm_xmmm32, Code::Addsd_xmm_xmmm64, Code::Addps_xmm_xmmm128,
            Code::Addpd_xmm_xmmm128, Code::Subss_xmm_xmmm32, Code::Subsd_xmm_xmmm64,
            Code::Subps_xmm_xmmm128, Code::Subpd_xmm_xmmm128, Code::Mulss_xmm_xmmm32,
            Code::Mulsd_xmm_xmmm64, Code::Mulps_xmm_xmmm128, Code::Mulpd_xmm_xmmm128,
            Code::Divss_xmm_xmmm32, Code::Divsd_xmm_xmmm64, Code::Divps_xmm_xmmm128,
            Code::Divpd_xmm_xmmm128, Code::Minss_xmm_xmmm32, Code::Minsd_xmm_xmmm64,
            Code::Minps_xmm_xmmm128, Code::Minpd_xmm_xmmm128, Code::Maxss_xmm_xmmm32,
            Code::Maxsd_xmm_xmmm64, Code::Maxps_xmm_xmmm128, Code::Maxpd_xmm_xmmm128,
            Code::Sqrtss_xmm_xmmm32, Code::Sqrtsd_xmm_xmmm64, Code::Sqrtps_xmm_xmmm128,
            Code::Sqrtpd_xmm_xmmm128, Code::Cvtss2sd_xmm_xmmm32, Code::Cvtsd2ss_xmm_xmmm64,
            Code::Cvtps2pd_xmm_xmmm64, Code::Cvtpd2ps_xmm_xmmm128, Code::Cvtdq2ps_xmm_xmmm128,
            Code::Cvtdq2pd_xmm_xmmm64, Code::Cvtps2dq_xmm_xmmm128, Code::Cvttps2dq_xmm_xmmm128,
            Code::Cvtpd2dq_xmm_xmmm128, Code::Cvttpd2dq_xmm_xmmm128, Code::Ucomiss_xmm_xmmm32,
            Code::Ucomisd_xmm_xmmm64, Code::Comiss_xmm_xmmm32, Code::Comisd_xmm_xmmm64,
        ];
        let (mut uc, mut random) = (machine(), Random(0x9E37_79B9_7F4A_7C15));
        for code in codes {
            let register = Instruction::with2(code, Operand::XMM0, Operand::XMM1).unwrap();
            compare(&mut uc, &mut random, &register, STATUS);
            let memory = Instruction::with2(code, Operand::XMM0, source()).unwrap();
            compare(&mut uc, &mut random, &memory, STATUS);
        }
    }

    #[test]
    fn immediate_forms_match_the_processor() {
        #[rustfmt::skip]
        let shifts = [
            Code::Psllw_xmm_imm8, Code::Pslld_xmm_imm8, Code::Psllq_xmm_imm8,
            Code::Psrlw_xmm_imm8, Code::Psrld_xmm_imm8, Code::Psrlq_xmm_imm8,
            Code::Psraw_xmm_imm8, Code::Psrad_xmm_imm8, Code::Pslldq_xmm_imm8,
            Code::Psrldq_xmm_imm8,
        ];
        #[rustfmt::skip]
        let selections = [
            Code::Pshufd_xmm_xmmm128_imm8, Code::Pshuflw_xmm_xmmm128_imm8,
            Code::Pshufhw_xmm_xmmm128_imm8, Code::Shufps_xmm_xmmm128_imm8,
            Code::Shufpd_xmm_xmmm128_imm8, Code::Cmpss_xmm_xmmm32_imm8,
            Code::Cmpsd_xmm_xmmm64_imm8, Code::Cmpps_xmm_xmmm128_imm8,
            Code::Cmppd_xmm_xmmm128_imm8,
        ];
        let (mut uc, mut random) = (machine(), Random(0x1234_5678_9ABC_DEF1));
        for value in [0i32, 1, 4, 7, 8, 15, 16, 31, 33, 64, 0x1B, 0xE4, 0xFF] {
            for code in shifts {
                let instruction = Instruction::with2(code, Operand::XMM0, value).unwrap();
                compare(&mut uc, &mut random, &instruction, STATUS);
            }
            for code in selections {
                let value = if code.mnemonic() == Mnemonic::Pshufd {
                    value
                } else {
                    value & 0x7F
                };
                let comparing = !matches!(
                    code.mnemonic(),
                    Mnemonic::Pshufd
                        | Mnemonic::Pshuflw
                        | Mnemonic::Pshufhw
                        | Mnemonic::Shufps
                        | Mnemonic::Shufpd
                );
                let value = if comparing { value & 7 } else { value };
                let register =
                    Instruction::with3(code, Operand::XMM0, Operand::XMM1, value).unwrap();
                compare(&mut uc, &mut random, &register, STATUS);
                let memory = Instruction::with3(code, Operand::XMM0, source(), value).unwrap();
                compare(&mut uc, &mut random, &memory, STATUS);
            }
        }
    }

    #[test]
    fn general_register_forms_match_the_processor() {
        let (mut uc, mut random) = (machine(), Random(0x0F0F_1234_ABCD_0001));
        #[rustfmt::skip]
        let into_vector = [
            (Code::Movd_xmm_rm32, Operand::EAX), (Code::Movq_xmm_rm64, Operand::RAX),
            (Code::Cvtsi2ss_xmm_rm32, Operand::ECX), (Code::Cvtsi2ss_xmm_rm64, Operand::RCX),
            (Code::Cvtsi2sd_xmm_rm32, Operand::ECX), (Code::Cvtsi2sd_xmm_rm64, Operand::RCX),
        ];
        for (code, register) in into_vector {
            for instruction in [
                Instruction::with2(code, Operand::XMM0, register).unwrap(),
                Instruction::with2(code, Operand::XMM0, source()).unwrap(),
            ] {
                compare(&mut uc, &mut random, &instruction, STATUS);
            }
        }
        #[rustfmt::skip]
        let from_vector = [
            (Code::Movd_rm32_xmm, Operand::EAX), (Code::Movq_rm64_xmm, Operand::RAX),
            (Code::Cvtss2si_r32_xmmm32, Operand::EAX), (Code::Cvtss2si_r64_xmmm32, Operand::RAX),
            (Code::Cvtsd2si_r32_xmmm64, Operand::EAX), (Code::Cvtsd2si_r64_xmmm64, Operand::RAX),
            (Code::Cvttss2si_r32_xmmm32, Operand::EAX), (Code::Cvttss2si_r64_xmmm32, Operand::RAX),
            (Code::Cvttsd2si_r32_xmmm64, Operand::EAX), (Code::Cvttsd2si_r64_xmmm64, Operand::RAX),
            (Code::Pmovmskb_r32_xmm, Operand::EAX), (Code::Movmskps_r32_xmm, Operand::EAX),
            (Code::Movmskpd_r32_xmm, Operand::EAX), (Code::Pmovmskb_r64_xmm, Operand::RAX),
        ];
        for (code, register) in from_vector {
            let instruction = Instruction::with2(code, register, Operand::XMM1).unwrap();
            compare(&mut uc, &mut random, &instruction, STATUS);
        }
        for selector in [0i32, 3, 7] {
            let insert = Code::Pinsrw_xmm_r32m16_imm8;
            for instruction in [
                Instruction::with3(insert, Operand::XMM0, Operand::EAX, selector).unwrap(),
                Instruction::with3(insert, Operand::XMM0, source(), selector).unwrap(),
                Instruction::with3(
                    Code::Pextrw_r32_xmm_imm8,
                    Operand::EAX,
                    Operand::XMM1,
                    selector,
                )
                .unwrap(),
            ] {
                compare(&mut uc, &mut random, &instruction, STATUS);
            }
        }
    }

    #[test]
    fn stores_and_partial_moves_match_the_processor() {
        let (mut uc, mut random) = (machine(), Random(0x7777_1234_ABCD_0003));
        #[rustfmt::skip]
        let stores = [
            Code::Movaps_xmmm128_xmm, Code::Movups_xmmm128_xmm, Code::Movdqa_xmmm128_xmm,
            Code::Movdqu_xmmm128_xmm, Code::Movss_xmmm32_xmm, Code::Movsd_xmmm64_xmm,
            Code::Movq_xmmm64_xmm, Code::Movd_rm32_xmm, Code::Movq_rm64_xmm,
            Code::Movlps_m64_xmm, Code::Movhps_m64_xmm, Code::Movlpd_m64_xmm,
            Code::Movhpd_m64_xmm, Code::Movntps_m128_xmm, Code::Movntpd_m128_xmm,
            Code::Movntdq_m128_xmm,
        ];
        for code in stores {
            let instruction = Instruction::with2(code, source(), Operand::XMM1).unwrap();
            compare(&mut uc, &mut random, &instruction, STATUS);
        }
        for code in [
            Code::Movlps_xmm_m64,
            Code::Movhps_xmm_m64,
            Code::Movlpd_xmm_m64,
            Code::Movhpd_xmm_m64,
        ] {
            let instruction = Instruction::with2(code, Operand::XMM0, source()).unwrap();
            compare(&mut uc, &mut random, &instruction, STATUS);
        }
        for code in [Code::Movhlps_xmm_xmm, Code::Movlhps_xmm_xmm] {
            let instruction = Instruction::with2(code, Operand::XMM0, Operand::XMM1).unwrap();
            compare(&mut uc, &mut random, &instruction, STATUS);
        }
        for (code, register) in [
            (Code::Movnti_m32_r32, Operand::EAX),
            (Code::Movnti_m64_r64, Operand::RAX),
        ] {
            let instruction = Instruction::with2(code, source(), register).unwrap();
            compare(&mut uc, &mut random, &instruction, STATUS);
        }
    }

    #[test]
    fn integer_extensions_match_the_processor() {
        let (mut uc, mut random) = (machine(), Random(0xDEAD_BEEF_0BAD_F00D));
        for (code, register, defined) in [
            (Code::Popcnt_r16_rm16, Operand::AX, STATUS),
            (Code::Popcnt_r32_rm32, Operand::EAX, STATUS),
            (Code::Popcnt_r64_rm64, Operand::RAX, STATUS),
            (Code::Tzcnt_r16_rm16, Operand::AX, CARRY | ZERO),
            (Code::Tzcnt_r32_rm32, Operand::EAX, CARRY | ZERO),
            (Code::Tzcnt_r64_rm64, Operand::RAX, CARRY | ZERO),
            (Code::Lzcnt_r16_rm16, Operand::AX, CARRY | ZERO),
            (Code::Lzcnt_r32_rm32, Operand::EAX, CARRY | ZERO),
            (Code::Lzcnt_r64_rm64, Operand::RAX, CARRY | ZERO),
            (Code::Movbe_r16_m16, Operand::AX, STATUS),
            (Code::Movbe_r32_m32, Operand::EAX, STATUS),
            (Code::Movbe_r64_m64, Operand::RAX, STATUS),
        ] {
            let instruction = Instruction::with2(code, register, source()).unwrap();
            compare(&mut uc, &mut random, &instruction, defined);
        }
        for (code, register) in [
            (Code::Movbe_m16_r16, Operand::CX),
            (Code::Movbe_m32_r32, Operand::ECX),
            (Code::Movbe_m64_r64, Operand::RCX),
        ] {
            let instruction = Instruction::with2(code, source(), register).unwrap();
            compare(&mut uc, &mut random, &instruction, STATUS);
        }
        for code in [Code::Cmpxchg8b_m64, Code::Cmpxchg16b_m128] {
            let instruction = Instruction::with1(code, source()).unwrap();
            compare(&mut uc, &mut random, &instruction, STATUS);
        }
    }

    #[test]
    fn segment_registers_move_through_the_stack() {
        #[rustfmt::skip]
        let code = [
            0xB8, 0xFF, 0xFF, 0xFF, 0xFF, // mov eax, -1
            0x50, 0x58, // push eax; pop eax
            0x0F, 0xA0, // push fs, over the ones just left there
            0x8F, 0x05, 0x00, 0x10, 0x40, 0x00, // pop dword [DATA]
            0x0E, // push cs
            0x8F, 0x05, 0x04, 0x10, 0x40, 0x00, // pop dword [DATA+4]
            0x31, 0xC0, // xor eax, eax
            0x66, 0x16, // push ss, as a word
            0x66, 0x58, // pop ax
            0xA3, 0x08, 0x10, 0x40, 0x00, // mov [DATA+8], eax
            0x6A, 0x00, 0x07, // push 0; pop es
            0x1E, 0x07, // push ds; pop es
            0x06, // push es
            0x8F, 0x05, 0x0C, 0x10, 0x40, 0x00, // pop dword [DATA+0Ch]
            0x0F, 0xA0, // push fs
            0x6A, 0x00, 0x0F, 0xA1, // push 0; pop fs
            0x0F, 0xA1, // pop fs
            0x64, 0xA1, 0x04, 0x00, 0x00, 0x00, // mov eax, fs:[4]
            0xA3, 0x10, 0x10, 0x40, 0x00, // mov [DATA+10h], eax
        ];
        let stack_end = BIT32.stack_base + BIT32.stack_size;
        for mode in MODES {
            let mut uc = process(&BIT32, &[&code[..], &LEAVE].concat());
            let stack = read_register(&uc, Register::Esp);
            assert_eq!(run(&mut uc, mode), (EventKind::ModuleExit, OUTSIDE));
            assert_eq!(read_register(&uc, Register::Esp), stack);
            let answers = [0x53, 0x23, 0x2B, 0x2B, stack_end];
            for (index, answer) in answers.into_iter().enumerate() {
                let value = read_u32(&uc, DATA + index as u64 * 4).unwrap();
                assert_eq!(value, answer, "{}", index);
            }
        }
    }

    #[test]
    fn an_operand_larger_than_a_vector_is_declined() {
        #[rustfmt::skip]
        let programs: [&[u8]; 2] = [
            &[0x66, 0x0F, 0x38, 0xF8, 0x05], // movdir64b eax, [DATA]
            &[0xF3, 0x0F, 0x38, 0xDC, 0x25], // aesenc128kl xmm4, [DATA]
        ];
        for program in programs {
            let code = [program, &(DATA as u32).to_le_bytes()].concat();
            for mode in MODES {
                let failure = mode(&mut process(&BIT32, &code), IMAGE).unwrap().unwrap();
                assert!(failure.starts_with("unsupported instruction"), "{}", failure);
            }
        }
    }

    #[test]
    fn segment_registers_fill_eight_bytes_in_64_bit_code() {
        #[rustfmt::skip]
        let code = [
            0x48, 0x83, 0xC8, 0xFF, // or rax, -1
            0x50, 0x58, // push rax; pop rax
            0x0F, 0xA0, // push fs
            0x48, 0x8B, 0x04, 0x24, // mov rax, [rsp]
            0x0F, 0xA1, // pop fs
            0x48, 0x89, 0x04, 0x25, 0x00, 0x10, 0x40, 0x00, // mov [DATA], rax
            0x64, 0x8B, 0x04, 0x25, 0x04, 0x00, 0x00, 0x00, // mov eax, fs:[4]
            0x89, 0x04, 0x25, 0x08, 0x10, 0x40, 0x00, // mov [DATA+8], eax
        ];
        let program = [&in_long_mode(&code)[..], &LEAVE].concat();
        for mode in MODES {
            let mut uc = process(&BIT32, &program);
            assert_eq!(run(&mut uc, mode), (EventKind::ModuleExit, OUTSIDE));
            assert_eq!(uc.mem_read_as_vec(DATA, 8).unwrap(), 0x53u64.to_le_bytes());
            let stack_end = BIT32.stack_base + BIT32.stack_size;
            assert_eq!(read_u32(&uc, DATA + 8).unwrap(), stack_end);
        }
    }

    #[test]
    fn a_segment_whose_base_would_be_wrong_is_declined() {
        #[rustfmt::skip]
        let programs: [(&[u8], &str); 2] = [
            (&[0x0F, 0xA0, 0x07], "Popd_ES"), // push fs; pop es
            (&[
                0x1E, // push ds
                0x0F, 0xA0, 0x58, // push fs; pop eax
                0x8E, 0xD8, // mov ds, eax
                0x1F, // pop ds
            ], "Popd_DS"),
        ];
        for (program, instruction) in programs {
            for mode in MODES {
                let mut uc = process(&BIT32, program);
                let failure = mode(&mut uc, IMAGE).unwrap().unwrap();
                assert!(failure.contains(instruction), "{}", failure);
            }
        }
    }
}

/// What the comparison with the processor cannot reach.
#[cfg(test)]
mod addressing_tests {
    use x86rc_emu::Permission;

    use super::*;
    use crate::arch::{Arch, BIT32, BIT64};
    use crate::testing;

    const CODE: u64 = 0x10_0000;
    const DATA: u64 = 0x20_0000;

    fn run(arch: &'static Arch, code: &[u8], base: Option<Register>) -> Engine {
        let mut uc = testing::engine(arch);
        uc.mem_map(CODE, 0x1000, Permission::ALL).unwrap();
        uc.mem_map(DATA, 0x1000, Permission::ALL).unwrap();
        uc.mem_write(CODE, code).unwrap();
        uc.mem_write(DATA + 0x20, b"sixteen bytes in").unwrap();
        if let Some(base) = base {
            uc.reg_write(base, DATA).unwrap();
        }
        uc.add_unsupported_hook(execute);
        let end = CODE + code.len() as u64;
        uc.emu_start(CODE, Some(end), None, None).unwrap();
        return uc;
    }

    #[test]
    fn thirty_two_bit_code_addresses_memory_its_way() {
        #[rustfmt::skip]
        let code = [
            0xBE, 0x00, 0x00, 0x20, 0x00, // mov esi, DATA
            0xB9, 0x04, 0x00, 0x00, 0x00, // mov ecx, 4
            0x0F, 0x10, 0x44, 0xCE, 0x00, // movups xmm0, [esi+ecx*8]
            0x0F, 0x11, 0x05, 0x40, 0x00, 0x20, 0x00, // movups [DATA+40h], xmm0
            0x66, 0x0F, 0x7E, 0xC0, // movd eax, xmm0
        ];
        let uc = run(&BIT32, &code, None);
        assert_eq!(
            uc.mem_read_as_vec(DATA + 0x40, 16).unwrap(),
            b"sixteen bytes in"
        );
        let low = uc.reg_read(Register::Eax).unwrap();
        assert_eq!(low, u64::from(u32::from_le_bytes(*b"sixt")));
    }

    #[test]
    fn segment_and_instruction_relative_loads_work() {
        #[rustfmt::skip]
        let code = [
            0x65, 0x0F, 0x10, 0x04, 0x25, 0x20, 0x00, 0x00, 0x00, // movups xmm0, gs:[20h]
            0x0F, 0x11, 0x05, 0x30, 0x00, 0x10, 0x00, // movups [rip+100030h], xmm0
        ];
        let uc = run(&BIT64, &code, Some(Register::GsBase));
        assert_eq!(
            uc.mem_read_as_vec(DATA + 0x40, 16).unwrap(),
            b"sixteen bytes in"
        );
    }

    #[test]
    fn a_wide_store_into_the_image_counts_as_restored() {
        let mut uc = testing::engine(&BIT64);
        uc.mem_map(CODE, 0x1000, Permission::ALL).unwrap();
        uc.mem_map(DATA, 0x1000, Permission::ALL).unwrap();
        let tracer = uc.data_mut();
        (tracer.process.image_start, tracer.process.image_end) = (DATA, DATA + 0x1000);
        let range = (DATA, DATA + 0x1000, ".text".to_string());
        tracer.discovery.packed_ranges.push(range);
        uc.mem_write(CODE, &[0x0F, 0x11, 0x01]).unwrap(); // movups [rcx], xmm0
        uc.reg_write(Register::Rcx, DATA + 0x10).unwrap();
        uc.add_unsupported_hook(execute);
        uc.emu_start(CODE, Some(CODE + 3), None, None).unwrap();
        assert!(uc.data().unpack.written_pages.contains(&(DATA / 0x1000)));
    }

    #[test]
    fn what_cannot_run_ends_the_emulation() {
        let missing_memory = [0x0F, 0x10, 0x00]; // movups xmm0, [rax]
        let float_stack = [0xD8, 0xC1]; // fadd st, st(1)
        for code in [&missing_memory[..], &float_stack] {
            let mut uc = testing::engine(&BIT64);
            uc.mem_map(CODE, 0x1000, Permission::ALL).unwrap();
            uc.mem_write(CODE, code).unwrap();
            uc.add_unsupported_hook(execute);
            let end = CODE + code.len() as u64;
            assert!(uc.emu_start(CODE, Some(end), None, None).is_err());
        }
    }
}
