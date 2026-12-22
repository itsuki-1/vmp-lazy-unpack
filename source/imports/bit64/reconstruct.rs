use iced_x86::{Instruction, Register};

use crate::arch::BIT64;
use crate::binary::read_i32;
use crate::error::{error, Result};
use crate::imports::Backend;

const MINIMUM_INSTRUCTION_LENGTH: usize = 6;

fn is_rex(byte: u8) -> bool {
    return (0x40..=0x4F).contains(&byte);
}

fn is_candidate(data: &[u8], offset: usize) -> bool {
    let head = data[offset];
    if (0x48..=0x4F).contains(&head)
        && offset + 7 <= data.len()
        && data[offset + 1] == 0x8B
        && data[offset + 2] & 0xC7 == 0x05
    {
        return true;
    }
    if is_rex(head)
        && offset + 7 <= data.len()
        && data[offset + 1] == 0xFF
        && matches!(data[offset + 2], 0x15 | 0x25 | 0x35)
    {
        return true;
    }
    return head == 0xFF
        && matches!(data[offset + 1], 0x15 | 0x25 | 0x35)
        && !(offset != 0 && is_rex(data[offset - 1]));
}

/// The loop is here and not at the caller, so that the test is compiled into
/// it: it runs for every byte of code. All candidates have their opcode first
/// or second, and few bytes are one of the two opcodes.
fn next_candidate(data: &[u8], offset: usize) -> Option<usize> {
    let end = (data.len() + 1).saturating_sub(MINIMUM_INSTRUCTION_LENGTH);
    let is_opcode = |offset: usize| data[offset] == 0xFF || data[offset] == 0x8B;
    return (offset..end).find(|&offset| {
        (is_opcode(offset) || is_opcode(offset + 1)) && is_candidate(data, offset)
    });
}

fn memory_target(instruction: &Instruction) -> Option<u64> {
    return (instruction.memory_base() == Register::RIP)
        .then(|| instruction.memory_displacement64());
}

fn relative(next: u64, destination: u64) -> Result<[u8; 4]> {
    let displacement = i32::try_from(i128::from(destination) - i128::from(next))
        .map_err(|_| error(format!("iat target out of rel32 range at 0x{:X}", next)))?;
    return Ok(displacement.to_le_bytes());
}

fn encode_reference(instruction: &Instruction, destination: u64) -> Result<[u8; 4]> {
    return relative(instruction.next_ip(), destination);
}

fn encode_thunk(address: u64, destination: u64) -> Result<[u8; 6]> {
    let mut thunk = [0xFF, 0x25, 0, 0, 0, 0];
    thunk[2..].copy_from_slice(&relative(address + 6, destination)?);
    return Ok(thunk);
}

fn thunk_target(output: &[u8], offset: usize, thunk_va: u64) -> Result<u64> {
    let displacement = read_i32(output, offset + 2)?;
    return Ok((thunk_va + 6).wrapping_add_signed(i64::from(displacement)));
}

pub static BACKEND: Backend = Backend {
    arch: &BIT64,
    next_candidate,
    memory_target,
    encode_reference,
    encode_thunk,
    thunk_target,
};

#[cfg(test)]
mod tests {
    use super::*;

    /// Pseudo random bytes, most of which occur in references, so that every
    /// form and many near misses appear.
    fn code() -> Vec<u8> {
        const BYTES: [u8; 12] = [
            0xFF, 0x8B, 0x15, 0x25, 0x35, 0x05, 0x0D, 0x48, 0x4C, 0x41, 0xA1, 0x90,
        ];
        let mut state = 1u32;
        let mut next = || {
            state = state.wrapping_mul(1_103_515_245).wrapping_add(12_345);
            BYTES[(state >> 16) as usize % BYTES.len()]
        };
        return (0..20_000).map(|_| next()).collect();
    }

    #[test]
    fn the_search_finds_every_candidate() {
        let data = code();
        let expected: Vec<usize> = (0..=data.len() - 6)
            .filter(|&offset| is_candidate(&data, offset))
            .collect();
        let mut found = Vec::new();
        let mut offset = 0;
        while let Some(candidate) = next_candidate(&data, offset) {
            found.push(candidate);
            offset = candidate + 1;
        }
        assert!(expected.len() > 500);
        assert_eq!(found, expected);
    }

    #[test]
    fn the_search_ends_where_no_reference_fits() {
        let reference = [0xFF, 0x15, 0, 0, 0, 0];
        assert_eq!(next_candidate(&reference, 0), Some(0));
        assert_eq!(next_candidate(&reference, 1), None);
        assert_eq!(next_candidate(&reference[..5], 0), None);
        assert_eq!(next_candidate(&[], 0), None);
    }
}
