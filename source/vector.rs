use iced_x86::Mnemonic;

use crate::x86::signed;

const MAGNITUDE: u32 = 63;

fn mask(bits: u32) -> u64 {
    return u64::MAX >> (64 - bits);
}

fn lane(value: u128, bits: u32, index: u32) -> u64 {
    return (value >> (index * bits)) as u64 & mask(bits);
}

fn collect(bits: u32, lane: impl Fn(u32) -> u64) -> u128 {
    return (0..128 / bits).fold(0, |result, index| {
        result | u128::from(lane(index) & mask(bits)) << (index * bits)
    });
}

fn lanes(bits: u32, left: u128, right: u128, operation: impl Fn(u64, u64) -> u64) -> u128 {
    return collect(bits, |index| {
        operation(lane(left, bits, index), lane(right, bits, index))
    });
}

fn all_or_none(condition: bool) -> u64 {
    return if condition { u64::MAX } else { 0 };
}

fn saturated(value: i64, bits: u32) -> u64 {
    let limit = 1i64 << (bits - 1);
    return value.clamp(-limit, limit - 1) as u64;
}

fn interleave(bits: u32, left: u128, right: u128, high: bool) -> u128 {
    let first = if high { 64 / bits } else { 0 };
    return collect(bits, |index| {
        let source = if index % 2 == 0 { left } else { right };
        lane(source, bits, first + index / 2)
    });
}

/// Narrows the `bits` wide lanes of both operands to half their width.
fn pack(bits: u32, left: u128, right: u128, narrow: impl Fn(i64) -> u64) -> u128 {
    let count = 128 / bits;
    return collect(bits / 2, |index| {
        let source = if index < count { left } else { right };
        narrow(signed(lane(source, bits, index % count), bits))
    });
}

fn multiply_add(left: u64, right: u64) -> u64 {
    let product = |shift: u32| {
        let word = |value: u64| signed(value >> shift & 0xFFFF, 16);
        return word(left) * word(right);
    };
    return (product(0) + product(16)) as u64;
}

fn absolute_differences(left: u64, right: u64) -> u64 {
    let pairs = left.to_le_bytes().into_iter().zip(right.to_le_bytes());
    return pairs.map(|(a, b)| u64::from(a.abs_diff(b))).sum();
}

fn integer(mnemonic: Mnemonic, left: u128, right: u128) -> Option<u128> {
    return Some(match mnemonic {
        Mnemonic::Pand | Mnemonic::Andps | Mnemonic::Andpd => left & right,
        Mnemonic::Pandn | Mnemonic::Andnps | Mnemonic::Andnpd => !left & right,
        Mnemonic::Por | Mnemonic::Orps | Mnemonic::Orpd => left | right,
        Mnemonic::Pxor | Mnemonic::Xorps | Mnemonic::Xorpd => left ^ right,
        Mnemonic::Paddb => lanes(8, left, right, u64::wrapping_add),
        Mnemonic::Paddw => lanes(16, left, right, u64::wrapping_add),
        Mnemonic::Paddd => lanes(32, left, right, u64::wrapping_add),
        Mnemonic::Paddq => lanes(64, left, right, u64::wrapping_add),
        Mnemonic::Psubb => lanes(8, left, right, u64::wrapping_sub),
        Mnemonic::Psubw => lanes(16, left, right, u64::wrapping_sub),
        Mnemonic::Psubd => lanes(32, left, right, u64::wrapping_sub),
        Mnemonic::Psubq => lanes(64, left, right, u64::wrapping_sub),
        Mnemonic::Paddusb => lanes(8, left, right, |a, b| (a + b).min(0xFF)),
        Mnemonic::Paddusw => lanes(16, left, right, |a, b| (a + b).min(0xFFFF)),
        Mnemonic::Psubusb => lanes(8, left, right, u64::saturating_sub),
        Mnemonic::Psubusw => lanes(16, left, right, u64::saturating_sub),
        Mnemonic::Paddsb => lanes(8, left, right, |a, b| {
            saturated(signed(a, 8) + signed(b, 8), 8)
        }),
        Mnemonic::Paddsw => lanes(16, left, right, |a, b| {
            saturated(signed(a, 16) + signed(b, 16), 16)
        }),
        Mnemonic::Psubsb => lanes(8, left, right, |a, b| {
            saturated(signed(a, 8) - signed(b, 8), 8)
        }),
        Mnemonic::Psubsw => lanes(16, left, right, |a, b| {
            saturated(signed(a, 16) - signed(b, 16), 16)
        }),
        Mnemonic::Pmullw => lanes(16, left, right, u64::wrapping_mul),
        Mnemonic::Pmulhuw => lanes(16, left, right, |a, b| a * b >> 16),
        Mnemonic::Pmulhw => lanes(16, left, right, |a, b| {
            (signed(a, 16) * signed(b, 16) >> 16) as u64
        }),
        Mnemonic::Pmuludq => lanes(64, left, right, |a, b| (a & mask(32)) * (b & mask(32))),
        Mnemonic::Pmaddwd => lanes(32, left, right, multiply_add),
        Mnemonic::Psadbw => lanes(64, left, right, absolute_differences),
        Mnemonic::Pavgb => lanes(8, left, right, |a, b| (a + b + 1) >> 1),
        Mnemonic::Pavgw => lanes(16, left, right, |a, b| (a + b + 1) >> 1),
        Mnemonic::Pminub => lanes(8, left, right, u64::min),
        Mnemonic::Pmaxub => lanes(8, left, right, u64::max),
        Mnemonic::Pminsw => lanes(16, left, right, |a, b| {
            signed(a, 16).min(signed(b, 16)) as u64
        }),
        Mnemonic::Pmaxsw => lanes(16, left, right, |a, b| {
            signed(a, 16).max(signed(b, 16)) as u64
        }),
        Mnemonic::Pcmpeqb => lanes(8, left, right, |a, b| all_or_none(a == b)),
        Mnemonic::Pcmpeqw => lanes(16, left, right, |a, b| all_or_none(a == b)),
        Mnemonic::Pcmpeqd => lanes(32, left, right, |a, b| all_or_none(a == b)),
        Mnemonic::Pcmpgtb => lanes(8, left, right, |a, b| {
            all_or_none(signed(a, 8) > signed(b, 8))
        }),
        Mnemonic::Pcmpgtw => lanes(16, left, right, |a, b| {
            all_or_none(signed(a, 16) > signed(b, 16))
        }),
        Mnemonic::Pcmpgtd => lanes(32, left, right, |a, b| {
            all_or_none(signed(a, 32) > signed(b, 32))
        }),
        Mnemonic::Punpcklbw => interleave(8, left, right, false),
        Mnemonic::Punpcklwd => interleave(16, left, right, false),
        Mnemonic::Punpckldq | Mnemonic::Unpcklps => interleave(32, left, right, false),
        Mnemonic::Punpcklqdq | Mnemonic::Unpcklpd => interleave(64, left, right, false),
        Mnemonic::Punpckhbw => interleave(8, left, right, true),
        Mnemonic::Punpckhwd => interleave(16, left, right, true),
        Mnemonic::Punpckhdq | Mnemonic::Unpckhps => interleave(32, left, right, true),
        Mnemonic::Punpckhqdq | Mnemonic::Unpckhpd => interleave(64, left, right, true),
        Mnemonic::Packsswb => pack(16, left, right, |value| saturated(value, 8)),
        Mnemonic::Packssdw => pack(32, left, right, |value| saturated(value, 16)),
        Mnemonic::Packuswb => pack(16, left, right, |value| value.clamp(0, 0xFF) as u64),
        _ => return None,
    });
}

#[derive(Clone, Copy)]
enum Float {
    Add,
    Subtract,
    Multiply,
    Divide,
    Minimum,
    Maximum,
    SquareRoot,
}

macro_rules! float_operation {
    ($operation:expr, $left:expr, $right:expr, $float:ty, $bits:ty) => {{
        let left = <$float>::from_bits($left as $bits);
        let right = <$float>::from_bits($right as $bits);
        let quiet: $bits = 1 << (<$float>::MANTISSA_DIGITS - 2);
        let result = match $operation {
            // Unordered and equal operands give the second one.
            Float::Minimum if left < right => left,
            Float::Maximum if left > right => left,
            Float::Minimum | Float::Maximum => right,
            Float::SquareRoot if right.is_nan() => <$float>::from_bits(right.to_bits() | quiet),
            Float::SquareRoot if right < 0.0 => -<$float>::NAN.abs(),
            Float::SquareRoot => right.sqrt(),
            _ if left.is_nan() => <$float>::from_bits(left.to_bits() | quiet),
            _ if right.is_nan() => <$float>::from_bits(right.to_bits() | quiet),
            _ => {
                let result = match $operation {
                    Float::Add => left + right,
                    Float::Subtract => left - right,
                    Float::Multiply => left * right,
                    _ => left / right,
                };
                // An invalid operation gives the negative quiet one.
                if result.is_nan() {
                    -<$float>::NAN.abs()
                } else {
                    result
                }
            }
        };
        u64::from(result.to_bits())
    }};
}

fn float(operation: Float, bits: u32, left: u64, right: u64) -> u64 {
    return if bits == 32 {
        float_operation!(operation, left, right, f32, u32)
    } else {
        float_operation!(operation, left, right, f64, u64)
    };
}

fn as_double(value: u64, bits: u32) -> f64 {
    return if bits == 32 {
        f64::from(f32::from_bits(value as u32))
    } else {
        f64::from_bits(value)
    };
}

/// Replaces the lowest lane, as scalar instructions do.
fn merge(bits: u32, left: u128, value: u64) -> u128 {
    return left & !u128::from(mask(bits)) | u128::from(value & mask(bits));
}

fn arithmetic(mnemonic: Mnemonic, left: u128, right: u128) -> Option<u128> {
    let (operation, bits, scalar) = match mnemonic {
        Mnemonic::Addss => (Float::Add, 32, true),
        Mnemonic::Addsd => (Float::Add, 64, true),
        Mnemonic::Addps => (Float::Add, 32, false),
        Mnemonic::Addpd => (Float::Add, 64, false),
        Mnemonic::Subss => (Float::Subtract, 32, true),
        Mnemonic::Subsd => (Float::Subtract, 64, true),
        Mnemonic::Subps => (Float::Subtract, 32, false),
        Mnemonic::Subpd => (Float::Subtract, 64, false),
        Mnemonic::Mulss => (Float::Multiply, 32, true),
        Mnemonic::Mulsd => (Float::Multiply, 64, true),
        Mnemonic::Mulps => (Float::Multiply, 32, false),
        Mnemonic::Mulpd => (Float::Multiply, 64, false),
        Mnemonic::Divss => (Float::Divide, 32, true),
        Mnemonic::Divsd => (Float::Divide, 64, true),
        Mnemonic::Divps => (Float::Divide, 32, false),
        Mnemonic::Divpd => (Float::Divide, 64, false),
        Mnemonic::Minss => (Float::Minimum, 32, true),
        Mnemonic::Minsd => (Float::Minimum, 64, true),
        Mnemonic::Minps => (Float::Minimum, 32, false),
        Mnemonic::Minpd => (Float::Minimum, 64, false),
        Mnemonic::Maxss => (Float::Maximum, 32, true),
        Mnemonic::Maxsd => (Float::Maximum, 64, true),
        Mnemonic::Maxps => (Float::Maximum, 32, false),
        Mnemonic::Maxpd => (Float::Maximum, 64, false),
        Mnemonic::Sqrtss => (Float::SquareRoot, 32, true),
        Mnemonic::Sqrtsd => (Float::SquareRoot, 64, true),
        Mnemonic::Sqrtps => (Float::SquareRoot, 32, false),
        Mnemonic::Sqrtpd => (Float::SquareRoot, 64, false),
        _ => return None,
    };
    let apply = |left: u64, right: u64| float(operation, bits, left, right);
    return Some(if scalar {
        merge(bits, left, apply(lane(left, bits, 0), lane(right, bits, 0)))
    } else {
        lanes(bits, left, right, apply)
    });
}

/// How `mxcsr` says to round, or how a truncating instruction does.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Rounding {
    Nearest,
    Down,
    Up,
    Truncate,
}

impl Rounding {
    pub fn from_control(mxcsr: u64) -> Rounding {
        return match mxcsr >> 13 & 3 {
            0 => Rounding::Nearest,
            1 => Rounding::Down,
            2 => Rounding::Up,
            _ => Rounding::Truncate,
        };
    }

    fn apply(self, value: f64) -> f64 {
        return match self {
            Rounding::Nearest => value.round_ties_even(),
            Rounding::Down => value.floor(),
            Rounding::Up => value.ceil(),
            Rounding::Truncate => value.trunc(),
        };
    }
}

/// Converts the lowest `bits` wide float to an integer of `width` bits. What
/// does not fit becomes the smallest one.
pub fn to_integer(value: u128, bits: u32, width: u32, rounding: Rounding) -> u64 {
    let limit = 2f64.powi(width as i32 - 1);
    let rounded = rounding.apply(as_double(lane(value, bits, 0), bits));
    if rounded >= -limit && rounded < limit {
        return rounded as i64 as u64 & mask(width);
    }
    return 1 << (width - 1);
}

/// Replaces the lowest `bits` wide float with an integer of `width` bits.
pub fn from_integer(left: u128, value: u64, width: u32, bits: u32) -> u128 {
    let value = signed(value, width);
    return merge(
        bits,
        left,
        if bits == 32 {
            u64::from((value as f32).to_bits())
        } else {
            (value as f64).to_bits()
        },
    );
}

fn conversion(mnemonic: Mnemonic, left: u128, right: u128, rounding: Rounding) -> Option<u128> {
    let narrow = |value: f64| u64::from((value as f32).to_bits());
    let integers = |bits: u32, rounding: Rounding| {
        collect(32, |index| {
            if index * bits >= 128 {
                return 0;
            }
            return to_integer(right >> (index * bits), bits, 32, rounding);
        })
    };
    return Some(match mnemonic {
        Mnemonic::Cvtss2sd => merge(64, left, as_double(lane(right, 32, 0), 32).to_bits()),
        Mnemonic::Cvtsd2ss => merge(32, left, narrow(as_double(lane(right, 64, 0), 64))),
        Mnemonic::Cvtps2pd => collect(64, |index| as_double(lane(right, 32, index), 32).to_bits()),
        Mnemonic::Cvtpd2ps => u128::from(
            narrow(as_double(lane(right, 64, 0), 64))
                | narrow(as_double(lane(right, 64, 1), 64)) << 32,
        ),
        Mnemonic::Cvtdq2ps => collect(32, |index| {
            u64::from((signed(lane(right, 32, index), 32) as f32).to_bits())
        }),
        Mnemonic::Cvtdq2pd => collect(64, |index| {
            (signed(lane(right, 32, index), 32) as f64).to_bits()
        }),
        Mnemonic::Cvtps2dq => integers(32, rounding),
        Mnemonic::Cvttps2dq => integers(32, Rounding::Truncate),
        Mnemonic::Cvtpd2dq => integers(64, rounding),
        Mnemonic::Cvttpd2dq => integers(64, Rounding::Truncate),
        _ => return None,
    });
}

/// Instructions that combine the destination with one source.
pub fn combine(mnemonic: Mnemonic, left: u128, right: u128, rounding: Rounding) -> Option<u128> {
    return integer(mnemonic, left, right)
        .or_else(|| arithmetic(mnemonic, left, right))
        .or_else(|| conversion(mnemonic, left, right, rounding));
}

/// Shifts by an immediate, or by the low half of a register.
pub fn shift(mnemonic: Mnemonic, value: u128, count: u64) -> Option<u128> {
    let left = |bits: u32| {
        lanes(bits, value, 0, |lane, _| {
            if count < u64::from(bits) {
                lane << count
            } else {
                0
            }
        })
    };
    let right = |bits: u32| {
        lanes(bits, value, 0, |lane, _| {
            if count < u64::from(bits) {
                lane >> count
            } else {
                0
            }
        })
    };
    let arithmetic = |bits: u32| {
        lanes(bits, value, 0, |lane, _| {
            (signed(lane, bits) >> count.min(MAGNITUDE.into())) as u64
        })
    };
    let bytes = count.min(16) as u32 * 8;
    return Some(match mnemonic {
        Mnemonic::Psllw => left(16),
        Mnemonic::Pslld => left(32),
        Mnemonic::Psllq => left(64),
        Mnemonic::Psrlw => right(16),
        Mnemonic::Psrld => right(32),
        Mnemonic::Psrlq => right(64),
        Mnemonic::Psraw => arithmetic(16),
        Mnemonic::Psrad => arithmetic(32),
        Mnemonic::Pslldq => value.checked_shl(bytes).unwrap_or(0),
        Mnemonic::Psrldq => value.checked_shr(bytes).unwrap_or(0),
        _ => return None,
    });
}

fn compared(predicate: u8, bits: u32, left: u64, right: u64) -> bool {
    let (left, right) = (as_double(left, bits), as_double(right, bits));
    let result = match predicate & 3 {
        0 => left == right,
        1 => left < right,
        2 => left <= right,
        _ => left.is_nan() || right.is_nan(),
    };
    return result != (predicate & 4 != 0);
}

/// Instructions that take a control byte.
pub fn select(mnemonic: Mnemonic, left: u128, right: u128, control: u8) -> Option<u128> {
    let field = |index: u32| u32::from(control >> (2 * index) & 3);
    let half = |first: u32| {
        collect(16, |index| {
            let inside = (first..first + 4).contains(&index);
            let from = if inside {
                first + field(index - first)
            } else {
                index
            };
            lane(right, 16, from)
        })
    };
    let compare = |bits: u32| {
        lanes(bits, left, right, |a, b| {
            all_or_none(compared(control, bits, a, b))
        })
    };
    return Some(match mnemonic {
        Mnemonic::Pshufd => collect(32, |index| lane(right, 32, field(index))),
        Mnemonic::Pshuflw => half(0),
        Mnemonic::Pshufhw => half(4),
        Mnemonic::Shufps => collect(32, |index| {
            lane(if index < 2 { left } else { right }, 32, field(index))
        }),
        Mnemonic::Shufpd => collect(64, |index| {
            let source = if index == 0 { left } else { right };
            lane(source, 64, u32::from(control >> index & 1))
        }),
        Mnemonic::Cmpps => compare(32),
        Mnemonic::Cmppd => compare(64),
        Mnemonic::Cmpss => merge(32, left, lane(compare(32), 32, 0)),
        Mnemonic::Cmpsd => merge(64, left, lane(compare(64), 64, 0)),
        Mnemonic::Pinsrw => {
            let slot = 16 * u32::from(control & 7);
            left & !(0xFFFF << slot) | (right & 0xFFFF) << slot
        }
        Mnemonic::Pextrw => u128::from(lane(right, 16, u32::from(control & 7))),
        _ => return None,
    });
}

/// Collects the top bit of every `bits` wide lane.
pub fn sign_mask(value: u128, bits: u32) -> u64 {
    return (0..128 / bits).fold(0, |result, index| {
        result | (lane(value, bits, index) >> (bits - 1)) << index
    });
}

/// Zero, parity and carry of an ordered compare of the lowest floats.
pub fn order(left: u128, right: u128, bits: u32) -> (bool, bool, bool) {
    let left = as_double(lane(left, bits, 0), bits);
    let right = as_double(lane(right, bits, 0), bits);
    return match left.partial_cmp(&right) {
        None => (true, true, true),
        Some(std::cmp::Ordering::Equal) => (true, false, false),
        Some(std::cmp::Ordering::Less) => (false, false, true),
        Some(std::cmp::Ordering::Greater) => (false, false, false),
    };
}
