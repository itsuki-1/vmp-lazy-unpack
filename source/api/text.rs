pub const ANSI_CODE_PAGE: u64 = 1252;
pub const OEM_CODE_PAGE: u64 = 437;

/// Characters 0x80 to 0x9F of code page 1252. The rest match Latin 1.
const ANSI_CONTROLS: [u16; 32] = [
    0x20AC, 0x0081, 0x201A, 0x0192, 0x201E, 0x2026, 0x2020, 0x2021, 0x02C6, 0x2030, 0x0160, 0x2039,
    0x0152, 0x008D, 0x017D, 0x008F, 0x0090, 0x2018, 0x2019, 0x201C, 0x201D, 0x2022, 0x2013, 0x2014,
    0x02DC, 0x2122, 0x0161, 0x203A, 0x0153, 0x009D, 0x017E, 0x0178,
];
/// Characters 0x80 to 0xFF of code page 437.
const OEM_UPPER: &str = "ÇüéâäàåçêëèïîìÄÅÉæÆôöòûùÿÖÜ¢£¥₧ƒáíóúñÑªº¿⌐¬½¼¡«»░▒▓│┤╡╢╖╕╣║╗╝╜╛┐└┴┬├─┼╞╟╚╔╩╦╠═╬╧╨╤╥╙╘╒╓╫╪┘┌█▄▌▐▀αßΓπΣσµτΦΘΩδ∞φε∩≡±≥≤⌠⌡÷≈°∙·√ⁿ²■\u{A0}";

const UPPER: u16 = 0x1;
const LOWER: u16 = 0x2;
const DIGIT: u16 = 0x4;
const SPACE: u16 = 0x8;
const PUNCTUATION: u16 = 0x10;
const CONTROL: u16 = 0x20;
const BLANK: u16 = 0x40;
const HEX_DIGIT: u16 = 0x80;
const ALPHABETIC: u16 = 0x100;
const DEFINED: u16 = 0x200;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum CodePage {
    Ansi,
    Oem,
    Ascii,
    Latin1,
    Utf8,
}

impl CodePage {
    pub fn from_number(number: u64) -> Option<CodePage> {
        return match number {
            0 | 3 | ANSI_CODE_PAGE => Some(CodePage::Ansi),
            1 | OEM_CODE_PAGE => Some(CodePage::Oem),
            20127 => Some(CodePage::Ascii),
            28591 => Some(CodePage::Latin1),
            65001 => Some(CodePage::Utf8),
            _ => None,
        };
    }

    pub fn maximum_length(self) -> u64 {
        return if self == CodePage::Utf8 { 4 } else { 1 };
    }

    fn character(self, byte: u8) -> u16 {
        return match self {
            CodePage::Ansi if (0x80..0xA0).contains(&byte) => {
                ANSI_CONTROLS[usize::from(byte - 0x80)]
            }
            CodePage::Oem if byte >= 0x80 => {
                let character = OEM_UPPER.chars().nth(usize::from(byte - 0x80));
                character.map_or(0, |character| character as u16)
            }
            CodePage::Ascii => u16::from(byte & 0x7F),
            _ => u16::from(byte),
        };
    }

    /// Returns nothing when `strict` and the bytes are malformed.
    pub fn decode(self, bytes: &[u8], strict: bool) -> Option<Vec<u16>> {
        if self != CodePage::Utf8 {
            return Some(bytes.iter().map(|byte| self.character(*byte)).collect());
        }
        return match std::str::from_utf8(bytes) {
            Ok(text) => Some(text.encode_utf16().collect()),
            Err(_) if strict => None,
            Err(_) => Some(String::from_utf8_lossy(bytes).encode_utf16().collect()),
        };
    }

    /// Also returns whether a character was missing and became `default`.
    pub fn encode(self, units: &[u16], default: u8) -> (Vec<u8>, bool) {
        if self == CodePage::Utf8 {
            return (String::from_utf16_lossy(units).into_bytes(), false);
        }
        let mut replaced = false;
        let bytes = units
            .iter()
            .map(|&unit| {
                let byte = (0..=u8::MAX).find(|byte| self.character(*byte) == unit);
                replaced |= byte.is_none();
                return byte.unwrap_or(default);
            })
            .collect();
        return (bytes, replaced);
    }
}

pub fn units(bytes: &[u8]) -> Vec<u16> {
    return bytes
        .chunks_exact(2)
        .map(|pair| u16::from_le_bytes([pair[0], pair[1]]))
        .collect();
}

pub fn bytes(units: &[u16]) -> Vec<u8> {
    return units.iter().flat_map(|unit| unit.to_le_bytes()).collect();
}

fn lower(character: char) -> Option<char> {
    let mut lowered = character.to_lowercase();
    return lowered.next().filter(|_| lowered.next().is_none());
}

fn upper(character: char) -> Option<char> {
    let mut raised = character.to_uppercase();
    return raised.next().filter(|_| raised.next().is_none());
}

/// Windows only maps between pairs. A character whose counterpart leads to
/// another one, like the long s, stays as it is.
fn mapped(unit: u16, map: fn(char) -> Option<char>, back: fn(char) -> Option<char>) -> u16 {
    let counterpart = char::from_u32(unit.into())
        .and_then(|character| map(character).filter(|other| back(*other) == Some(character)));
    return counterpart
        .and_then(|character| u16::try_from(u32::from(character)).ok())
        .unwrap_or(unit);
}

pub fn lowercase(unit: u16) -> u16 {
    return mapped(unit, lower, upper);
}

pub fn uppercase(unit: u16) -> u16 {
    return mapped(unit, upper, lower);
}

/// `CT_CTYPE1` flags, which the runtime builds its `isalpha` tables from.
pub fn character_type(unit: u16) -> u16 {
    let Some(character) = char::from_u32(unit.into()) else {
        return 0;
    };
    // The euro and trademark signs and the spacing accents have no class.
    if matches!(unit, 0x20AC | 0x2122 | 0x02C6 | 0x02DC) {
        return DEFINED;
    }
    let (letter, digit) = (character.is_alphabetic(), character.is_ascii_digit());
    let (space, control) = (character.is_whitespace(), character.is_control());
    // Superscript digits, ordinals, the micro sign and the soft hyphen count
    // as punctuation on top of what they are.
    let superscript = matches!(unit, 0xB2 | 0xB3 | 0xB9);
    let doubled = matches!(unit, 0xAA | 0xB5 | 0xBA);
    let flags = [
        (character.is_uppercase(), UPPER),
        (character.is_lowercase(), LOWER),
        (digit || superscript, DIGIT),
        (space, SPACE),
        (
            doubled || !(letter || digit || space || control),
            PUNCTUATION,
        ),
        (control || unit == 0xAD, CONTROL),
        (matches!(character, ' ' | '\t' | '\u{A0}'), BLANK),
        (character.is_ascii_hexdigit(), HEX_DIGIT),
        (letter, ALPHABETIC),
    ];
    return flags
        .into_iter()
        .filter(|(set, _)| *set)
        .fold(DEFINED, |types, (_, flag)| types | flag);
}

#[cfg(all(test, windows))]
mod tests {
    use super::*;

    const LOCALE: u32 = 0x409;

    #[link(name = "kernel32")]
    extern "system" {
        fn MultiByteToWideChar(
            page: u32,
            flags: u32,
            source: *const u8,
            count: i32,
            output: *mut u16,
            capacity: i32,
        ) -> i32;
        fn GetStringTypeW(kind: u32, source: *const u16, count: i32, output: *mut u16) -> i32;
        fn LCMapStringW(
            locale: u32,
            flags: u32,
            source: *const u16,
            count: i32,
            output: *mut u16,
            capacity: i32,
        ) -> i32;
    }

    #[test]
    fn code_pages_match_windows() {
        for (number, page) in [
            (1252, CodePage::Ansi),
            (437, CodePage::Oem),
            (28591, CodePage::Latin1),
        ] {
            for byte in 0..=u8::MAX {
                let mut unit = 0;
                unsafe { MultiByteToWideChar(number, 0, &byte, 1, &mut unit, 1) };
                assert_eq!(page.character(byte), unit, "{} 0x{:x}", number, byte);
                assert_eq!(page.encode(&[unit], b'?'), (vec![byte], false));
            }
        }
    }

    /// Everything a runtime builds its tables from.
    fn table_units() -> impl Iterator<Item = u16> {
        let bytes = || 0..=u8::MAX;
        return bytes()
            .map(|byte| CodePage::Ansi.character(byte))
            .chain(bytes().map(u16::from));
    }

    #[test]
    fn character_types_match_windows() {
        let mut different = Vec::new();
        for unit in table_units() {
            let mut expected = 0;
            unsafe { GetStringTypeW(1, &unit, 1, &mut expected) };
            if character_type(unit) != expected {
                different.push(format!(
                    "{:x}: {:x} not {:x}",
                    unit,
                    character_type(unit),
                    expected
                ));
            }
        }
        assert!(different.is_empty(), "{:?}", different);
    }

    #[test]
    fn case_mapping_matches_windows() {
        let mut different = Vec::new();
        for unit in table_units().chain(0x100..0x180) {
            for (flags, mapped) in [(0x100, lowercase(unit)), (0x200, uppercase(unit))] {
                let mut expected = 0;
                unsafe { LCMapStringW(LOCALE, flags, &unit, 1, &mut expected, 1) };
                if mapped != expected {
                    different.push(format!(
                        "{:x} {:x}: {:x} not {:x}",
                        flags, unit, mapped, expected
                    ));
                }
            }
        }
        assert!(different.is_empty(), "{:?}", different);
    }

    #[test]
    fn characters_outside_a_code_page_are_replaced() {
        assert_eq!(
            CodePage::Ansi.encode(&[0x41, 0x4E2D], b'!'),
            (b"A!".to_vec(), true)
        );
        assert_eq!(CodePage::Utf8.encode(&[0x4E2D], b'!'), ("中".into(), false));
        assert_eq!(CodePage::Utf8.decode(b"\xFF", true), None);
        assert_eq!(CodePage::from_number(936), None);
    }
}
