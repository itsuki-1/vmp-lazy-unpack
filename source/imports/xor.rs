use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::arch::Arch;
use crate::binary::{encode_u32, find_all, read_i32, read_u32};
use crate::catalog::Catalog;
use crate::error::{error, Result};
use crate::imports::{
    EncodedImport, EncodedImports, EncodedMetadata, EncodedTable, ImportKey, Symbol,
};
use crate::log::console;
use crate::pe::Pe;
use crate::windows::{normalize_module_name, ExportKey, STUB_SIZE};

const KNOWN_QUERIES: [&[u8; 26]; 2] = [
    b"ZwQueryInformationProcess\0",
    b"NtQueryInformationProcess\0",
];
const TABLE_RECORD_LIMIT: usize = 4096;
const TABLE_ROW_SIZE: usize = 12;
const SPELLINGS: usize = 4;
const SCAN_BLOCK: usize = 4096;
/// Neighbouring bytes tested before a key is solved for. Each pair rules out
/// all but one of 128 offsets.
const KEY_PAIRS: usize = 2;
/// Characters tested before a library name is read. Only the bare names of a
/// few libraries like msi are shorter, and testing less costs time in each run.
const NAME_START: usize = 4;
/// Extensions of the files that programs and drivers import from.
const LIBRARY_EXTENSIONS: [&str; 8] = ["dll", "exe", "sys", "drv", "ocx", "cpl", "ax", "bpl"];

/// What the protector encrypts the byte or character at `index` of a text or
/// of data with. It takes the low bits.
pub fn keystream(key: u32, index: usize) -> u32 {
    return key
        .rotate_left((index & 31) as u32)
        .wrapping_add(index as u32);
}

fn solve_key(window: &[u8], plain: &[u8]) -> Option<(u32, u32)> {
    let (mut key, mut mask) = (0u32, 0u32);
    for index in 0..plain.len() {
        let stream = (window[index] ^ plain[index]).wrapping_sub(index as u8);
        let shift = (index & 31) as u32;
        let bits = u32::from(stream).rotate_right(shift);
        let covered = 255u32.rotate_right(shift);
        if (key ^ bits) & mask & covered != 0 {
            return None;
        }
        key |= bits;
        mask |= covered;
    }
    return Some((key, mask));
}

/// Offsets where `accept` holds for each of the first `count` bytes. It gets
/// the index of the byte, the byte and the one behind it. Images are large, so
/// this works on blocks that the compiler can test with vector instructions.
fn matching_offsets(
    data: &[u8],
    count: usize,
    accept: impl Fn(usize, u8, u8) -> bool,
) -> Vec<usize> {
    let mut found = Vec::new();
    let end = data.len().saturating_sub(count);
    for start in (0..end).step_by(SCAN_BLOCK) {
        let length = SCAN_BLOCK.min(end - start);
        let mut matches = [0u8; SCAN_BLOCK];
        matches[..length].fill(1);
        for index in 0..count {
            let bytes = &data[start + index..=start + index + length];
            let pairs = bytes[..length].iter().zip(&bytes[1..]);
            for (matched, (byte, next)) in matches.iter_mut().zip(pairs) {
                *matched &= u8::from(accept(index, *byte, *next));
            }
        }
        for (position, chunk) in matches.as_chunks::<8>().0.iter().enumerate() {
            let mut rest = u64::from_le_bytes(*chunk);
            while rest != 0 {
                found.push(start + position * 8 + rest.trailing_zeros() as usize / 8);
                rest &= rest - 1;
            }
        }
    }
    return found;
}

/// Offsets where `plain` can be encrypted, each with the key bits that gives
/// away and a mask of them.
fn solve_keys(data: &[u8], plain: &[u8]) -> Vec<(usize, u32, u32)> {
    let stream = |index: usize, byte: u8| (byte ^ plain[index]).wrapping_sub(index as u8);
    // The key is rotated by one more bit for each byte, so only the lowest bit
    // of the next one is new.
    let offsets = matching_offsets(data, KEY_PAIRS, |index, byte, next| {
        (stream(index, byte) << 1) ^ stream(index + 1, next) < 2
    });
    return offsets
        .into_iter()
        .filter_map(|offset| {
            let window = data.get(offset..offset + plain.len())?;
            let (key, mask) = solve_key(window, plain)?;
            return Some((offset, key, mask));
        })
        .collect();
}

pub fn recover_keys(buffer: &[u8]) -> Vec<u32> {
    let mut keys: Vec<u32> = Vec::new();
    for plain in KNOWN_QUERIES {
        for (_, key, mask) in solve_keys(buffer, plain) {
            if mask == u32::MAX && !keys.contains(&key) {
                keys.push(key);
            }
        }
    }
    return keys;
}

fn decode_name(image: &[u8], rva: u64, key: u32) -> Option<String> {
    let start = usize::try_from(rva).ok()?;
    if start == 0 || start >= image.len() {
        return None;
    }
    let window = &image[start..image.len().min(start + 256)];
    let mut name = String::new();
    for (index, byte) in window.iter().enumerate() {
        let value = byte ^ keystream(key, index) as u8;
        if value == 0 {
            if index == 0 {
                return None;
            }
            return Some(name);
        }
        if !(32..=126).contains(&value) {
            return None;
        }
        name.push(char::from(value));
    }
    return None;
}

pub fn validate_metadata(pe: &Pe, record: &EncodedImport) -> Result<bool> {
    let offset = pe.file_offset(record.record_rva, 12)?;
    let slot = read_u32(&pe.data, offset + 4)?;
    let key = read_i32(&pe.data, offset + 8)?;
    return Ok(u64::from(slot) == record.slot_rva && key == record.key);
}

fn module_spelling(module: &str, spelling: usize) -> Vec<u8> {
    let mut spelled = match spelling {
        0 => module.as_bytes().to_vec(),
        1 => module.to_ascii_uppercase().into_bytes(),
        2 => {
            let mut capitalized = module.to_ascii_lowercase().into_bytes();
            if let Some(first) = capitalized.first_mut() {
                first.make_ascii_uppercase();
            }
            capitalized
        }
        _ => {
            let stem = module.rsplit_once('.').map_or(module, |(stem, _)| stem);
            let mut library = stem.to_ascii_uppercase().into_bytes();
            library.extend_from_slice(b".dll");
            library
        }
    };
    spelled.push(0);
    return spelled;
}

/// Lower case names that are encrypted with `key` and where they are.
fn library_names(image: &[u8], key: u32, accept: impl Fn(&str) -> bool) -> Vec<(usize, String)> {
    let starts = matching_offsets(image, NAME_START, |index, byte, _| {
        (32..=126).contains(&(byte ^ keystream(key, index) as u8))
    });
    return starts
        .into_iter()
        .filter_map(|name_rva| {
            let name = decode_name(image, name_rva as u64, key)?.to_ascii_lowercase();
            return accept(&name).then_some((name_rva, name));
        })
        .collect();
}

fn is_library(name: &str) -> bool {
    return name.rsplit_once('.').is_some_and(|(stem, extension)| {
        !stem.is_empty()
            && !stem.contains(['\\', '/', ':', '*', '?', '"', '<', '>', '|'])
            && LIBRARY_EXTENSIONS.contains(&extension)
    });
}

struct ModuleScan {
    module: String,
    base: u64,
    exports: OnceCell<HashMap<Symbol, u64>>,
}

impl ModuleScan {
    fn new(module: &str, base: u64) -> ModuleScan {
        return ModuleScan {
            module: module.to_string(),
            base,
            exports: OnceCell::new(),
        };
    }

    /// Ordinal of an export. A library the catalog does not have exports
    /// nothing that is known.
    fn ordinal(&self, catalog: &Catalog, symbol: &Symbol) -> Option<u64> {
        let exports = self.exports.get_or_init(|| {
            let mut exports = HashMap::new();
            for item in catalog.exports(&self.module).unwrap_or_default() {
                if let Ok(ordinal) = u16::try_from(item.ordinal) {
                    exports.insert(Symbol::Ordinal(ordinal), item.ordinal);
                }
                if let Some(name) = item.name.as_ref().filter(|name| !name.is_empty()) {
                    exports.insert(Symbol::Name(name.clone()), item.ordinal);
                }
            }
            return exports;
        });
        return exports.get(symbol).copied();
    }
}

/// What can be read of an import table.
struct Table {
    records: Vec<EncodedImport>,
    /// Symbols that the library is not known to export.
    unknown: Vec<Symbol>,
    /// Where the rows end, or why they break off.
    end: Result<usize>,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Hit {
    module: usize,
    key: usize,
    name_rva: usize,
}

pub struct XorImportDecoder<'a> {
    pub image_base: u64,
    pub module_bases: &'a BTreeMap<String, u64>,
    pub export_lookup: Option<&'a HashMap<(u64, ExportKey), u64>>,
    pub catalog: &'a Catalog,
    pub string_keys: &'a [u32],
    pub bootstrap_modules: &'a BTreeSet<&'a str>,
    pub arch: &'a Arch,
    pub require_initialized: bool,
}

impl XorImportDecoder<'_> {
    /// Reads a row and tells whether its export is known.
    fn read_row(
        &self,
        image: &[u8],
        module: &ModuleScan,
        string_key: u32,
        table_rva: usize,
        cursor: usize,
    ) -> Result<(EncodedImport, bool)> {
        let name = read_u32(image, cursor)?;
        let slot = read_u32(image, cursor + 4)?;
        let key = read_i32(image, cursor + 8)?;
        let stored = self
            .arch
            .read_ptr(image, slot as usize)
            .map_err(|_| error("a slot is outside the image"))?;
        let symbol = if name & 0x8000_0000 != 0 {
            u16::try_from(name & 0x7FFF_FFFF)
                .ok()
                .filter(|ordinal| *ordinal != 0)
                .map(Symbol::Ordinal)
                .ok_or_else(|| error("an ordinal is out of range"))?
        } else {
            decode_name(image, u64::from(name), string_key)
                .map(Symbol::Name)
                .ok_or_else(|| error("a name is not readable"))?
        };
        let ordinal = module.ordinal(self.catalog, &symbol);
        let emu_address = ordinal.and_then(|ordinal| match self.export_lookup {
            Some(exports) => exports
                .get(&(module.base, ExportKey::Ordinal(ordinal)))
                .copied(),
            // Nothing was emulated. `recover` makes an address up.
            None => Some(0),
        });
        let decoded = self.arch.add_key(stored, key);
        if self.require_initialized && emu_address.is_some_and(|address| address != decoded) {
            return Err(error("a slot is not initialized"));
        }
        let record = EncodedImport {
            module: module.module.clone(),
            symbol,
            slot_rva: u64::from(slot),
            emu_address: emu_address.unwrap_or_default(),
            encoded_value: stored,
            key,
            record_rva: cursor as u64,
            metadata: EncodedMetadata::Xor {
                table_rva: table_rva as u64,
            },
        };
        return Ok((record, emu_address.is_some()));
    }

    fn read_table(
        &self,
        image: &[u8],
        module: &ModuleScan,
        string_key: u32,
        table_rva: usize,
    ) -> Table {
        let mut table = Table {
            records: Vec::new(),
            unknown: Vec::new(),
            end: Err(error("it does not end")),
        };
        for index in 0..TABLE_RECORD_LIMIT {
            let cursor = table_rva + 4 + index * TABLE_ROW_SIZE;
            if read_u32(image, cursor).is_ok_and(|name| name == 0) {
                table.end = match table.unknown.first() {
                    // The emulated process had no address for it.
                    Some(symbol) if self.export_lookup.is_some() => {
                        Err(error(format!("{} is not exported", symbol)))
                    }
                    _ => Ok(cursor),
                };
                break;
            }
            match self.read_row(image, module, string_key, table_rva, cursor) {
                Ok((record, known)) => {
                    if !known {
                        table.unknown.push(record.symbol.clone());
                    }
                    table.records.push(record);
                }
                Err(reason) => {
                    table.end = Err(reason);
                    break;
                }
            }
        }
        return table;
    }

    fn get_table_key(
        &self,
        image: &[u8],
        module: &ModuleScan,
        table_rva: usize,
        known: u32,
        unknown: u32,
    ) -> Option<u32> {
        let mut found = None;
        let mut rest = 0u32;
        loop {
            let key = known | rest;
            let table = self.read_table(image, module, key, table_rva);
            // Many keys give readable names, but only one gives known ones.
            if table.end.is_ok() && !table.records.is_empty() && table.unknown.is_empty() {
                if found.is_some() {
                    return None;
                }
                found = Some(key);
            }
            rest = rest.wrapping_sub(unknown) & unknown;
            if rest == 0 {
                return found;
            }
        }
    }

    fn recover_module_keys(&self, image: &[u8], modules: &[ModuleScan]) -> Result<Vec<u32>> {
        let mut names: Vec<(Vec<u8>, &ModuleScan)> = Vec::new();
        for module in modules {
            if !self
                .bootstrap_modules
                .iter()
                .any(|name| name.eq_ignore_ascii_case(&module.module))
            {
                continue;
            }
            for spelling in 0..SPELLINGS {
                let plain = module_spelling(&module.module, spelling);
                if !names.iter().any(|(known, _)| *known == plain) {
                    names.push((plain, module));
                }
            }
        }
        let mut keys: Vec<u32> = Vec::new();
        for (plain, module) in &names {
            for (name_rva, known, mask) in solve_keys(image, plain) {
                for table_rva in find_all(image, &encode_u32(name_rva as u64)?) {
                    let key = self.get_table_key(image, module, table_rva, known, !mask);
                    if let Some(key) = key.filter(|key| !keys.contains(key)) {
                        keys.push(key);
                    }
                }
            }
        }
        return Ok(keys);
    }

    /// Finds the library names a table can start with. Without an emulated
    /// process, which would have loaded it, a table can also belong to a
    /// library that the catalog does not have, which is then added.
    fn find_libraries(
        &self,
        image: &[u8],
        keys: &[u32],
        modules: &mut Vec<ModuleScan>,
    ) -> Vec<Hit> {
        let any_library = self.export_lookup.is_none();
        let mut names: HashMap<String, usize> = modules
            .iter()
            .enumerate()
            .map(|(index, module)| (module.module.clone(), index))
            .collect();
        let mut hits: Vec<Hit> = Vec::new();
        for (key_index, key) in keys.iter().enumerate() {
            // The names come from the import descriptors of the program, so
            // they can lack the extension. Only known ones are told by that.
            let accept = |name: &str| {
                names.contains_key(&normalize_module_name(name))
                    || (any_library && is_library(name))
            };
            for (name_rva, name) in library_names(image, *key, accept) {
                let name = normalize_module_name(&name);
                let module = *names.entry(name).or_insert_with_key(|name| {
                    modules.push(ModuleScan::new(name, 0));
                    return modules.len() - 1;
                });
                hits.push(Hit {
                    module,
                    key: key_index,
                    name_rva,
                });
            }
        }
        hits.sort();
        return hits;
    }

    pub fn recover(&self, image: &[u8]) -> Result<EncodedImports> {
        let mut modules: Vec<ModuleScan> = Vec::with_capacity(self.module_bases.len());
        for (module, base) in self.module_bases {
            if !module.is_ascii() {
                return Err(error("non ascii import name"));
            }
            modules.push(ModuleScan::new(module, *base));
        }
        let module_keys;
        let keys = if self.string_keys.is_empty() {
            module_keys = self.recover_module_keys(image, &modules)?;
            module_keys.as_slice()
        } else {
            self.string_keys
        };
        let hits = self.find_libraries(image, keys, &mut modules);
        let mut tables: Vec<EncodedTable> = Vec::new();
        let mut slots: BTreeMap<u64, EncodedImport> = BTreeMap::new();
        let mut seen_tables: HashSet<usize> = HashSet::new();
        let mut addresses: HashMap<ImportKey, u64> = HashMap::new();
        let mut missing: BTreeMap<&str, HashSet<Symbol>> = BTreeMap::new();
        for hit in hits {
            let module = &modules[hit.module];
            let string_key = keys[hit.key];
            for table_rva in find_all(image, &encode_u32(hit.name_rva as u64)?) {
                if seen_tables.contains(&table_rva) {
                    continue;
                }
                let table = self.read_table(image, module, string_key, table_rva);
                if table.records.is_empty() {
                    // Something else that refers to the name.
                    continue;
                }
                let end = match table.end {
                    Ok(end) => end,
                    Err(reason) => {
                        console(&format!(
                            "skipped import table of {} at 0x{:x}, {}",
                            module.module, table_rva, reason.0
                        ));
                        continue;
                    }
                };
                seen_tables.insert(table_rva);
                if !table.unknown.is_empty() {
                    let symbols = missing.entry(&module.module).or_default();
                    symbols.extend(table.unknown);
                }
                for mut record in table.records {
                    if self.export_lookup.is_none() {
                        // The address only has to tell imports apart. They are
                        // counted up, because a range for each library of the
                        // catalog does not fit into 32 bits.
                        let next = self.arch.emu_module_base + addresses.len() as u64 * STUB_SIZE;
                        let key = record.symbol.key(&record.module);
                        record.emu_address = *addresses.entry(key).or_insert(next);
                    }
                    match slots.get(&record.slot_rva) {
                        Some(existing) => {
                            if (existing.emu_address, existing.key)
                                != (record.emu_address, record.key)
                            {
                                return Err(error("clashing encoded imports"));
                            }
                        }
                        None => {
                            slots.insert(record.slot_rva, record);
                        }
                    }
                }
                tables.push(EncodedTable {
                    rva: table_rva as u64,
                    end_rva: end as u64 + 4,
                    module: module.module.clone(),
                    string_key,
                });
            }
        }
        for (module, symbols) in missing {
            console(&format!(
                "kept {} imports of {} that are not in the catalog",
                symbols.len(),
                module
            ));
        }
        tables.sort_by_key(|table| table.rva);
        return Ok(EncodedImports {
            tables,
            imports: slots.into_values().collect(),
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arch::BIT64;
    use crate::testing::{catalog, xor_table, xor_text};

    const KEY: u32 = 0x1D10_2819;
    const LONG_NAME: &str = "InitializeCriticalSectionAndSpinCount";
    const EXPORTS: (&str, &[&str]) = ("kernel32.dll", &["Beep", LONG_NAME, "Sleep"]);

    /// Bytes without a pattern, with these texts put over them.
    fn noise(size: usize, texts: &[(usize, Vec<u8>)]) -> Vec<u8> {
        let mut state = 1u64;
        let mut data: Vec<u8> = (0..size)
            .map(|_| {
                state = state.wrapping_mul(0x5851_F42D_4C95_7F2D).wrapping_add(1);
                (state >> 56) as u8
            })
            .collect();
        for (offset, text) in texts {
            data[*offset..offset + text.len()].copy_from_slice(text);
        }
        return data;
    }

    fn decoder<'a>(
        module_bases: &'a BTreeMap<String, u64>,
        catalog: &'a Catalog,
        bootstrap_modules: &'a BTreeSet<&'a str>,
    ) -> XorImportDecoder<'a> {
        return XorImportDecoder {
            image_base: 0,
            module_bases,
            export_lookup: None,
            catalog,
            string_keys: &[],
            bootstrap_modules,
            arch: &BIT64,
            require_initialized: false,
        };
    }

    #[test]
    fn keys_are_found_wherever_the_text_is() {
        let size = 3 * SCAN_BLOCK + 100;
        let offsets = [0, SCAN_BLOCK - 1, 2 * SCAN_BLOCK - 9, size - 26];
        let texts: Vec<_> = (1u32..)
            .zip(offsets)
            .map(|(index, offset)| (offset, xor_text(KEY * index, "ZwQueryInformationProcess")))
            .collect();
        let data = noise(size, &texts);
        let keys: Vec<u32> = (1..=4).map(|index| KEY * index).collect();
        assert_eq!(recover_keys(&data), keys);

        // Short texts match by chance, which must not change either.
        for plain in [&b"abc"[..], b"abcd", b"user32.dll\0"] {
            let expected: Vec<_> = data
                .windows(plain.len())
                .enumerate()
                .filter_map(|(offset, window)| {
                    let (key, mask) = solve_key(window, plain)?;
                    return Some((offset, key, mask));
                })
                .collect();
            assert_eq!(solve_keys(&data, plain), expected);
        }
        assert!(recover_keys(&data[..20]).is_empty());
        assert!(recover_keys(&[]).is_empty());
    }

    #[test]
    fn a_table_gives_away_the_key() {
        let catalog = catalog(&BIT64, &[EXPORTS]);
        let bases = BTreeMap::from([("kernel32.dll".to_string(), 0)]);
        let bootstrap = BTreeSet::from(["kernel32.dll"]);
        let decoder = decoder(&bases, &catalog, &bootstrap);
        for name in [
            "kernel32.dll",
            "KERNEL32.DLL",
            "Kernel32.dll",
            "KERNEL32.dll",
        ] {
            let rva = SCAN_BLOCK - 40;
            let rows = [(LONG_NAME, 0x10, 5), ("#3", 0x18, 6), ("Sleep", 0x20, 7)];
            let table = xor_table(KEY, rva as u64, name, &rows);
            let image = noise(2 * SCAN_BLOCK, &[(rva, table)]);
            let recovered = decoder.recover(&image).unwrap();
            assert_eq!(recovered.tables.len(), 1, "{}", name);
            assert_eq!(recovered.tables[0].string_key, KEY);
            let slots: Vec<u64> = recovered.imports.iter().map(|item| item.slot_rva).collect();
            assert_eq!(slots, [0x10, 0x18, 0x20]);
        }
    }

    #[test]
    fn a_library_can_be_named_without_an_extension() {
        let catalog = catalog(&BIT64, &[EXPORTS]);
        let bases = BTreeMap::from([("kernel32.dll".to_string(), 0)]);
        let bootstrap = BTreeSet::new();
        let decoder = XorImportDecoder {
            string_keys: &[KEY],
            ..decoder(&bases, &catalog, &bootstrap)
        };
        let known = xor_table(KEY, 0x100, "KERNEL32", &[("Beep", 0x10, 5)]);
        // Any text could be the name of an unknown library.
        let other = xor_table(KEY, 0x200, "vendor", &[("open", 0x18, 6)]);
        let image = noise(2 * SCAN_BLOCK, &[(0x100, known), (0x200, other)]);
        let recovered = decoder.recover(&image).unwrap();
        assert_eq!(recovered.imports.len(), 1);
        assert_eq!(recovered.imports[0].module, "kernel32.dll");
    }

    #[test]
    fn broken_tables_are_given_up_with_a_reason() {
        let catalog = catalog(&BIT64, &[EXPORTS]);
        let bases = BTreeMap::from([("kernel32.dll".to_string(), 0x1000)]);
        let bootstrap = BTreeSet::new();
        let decoder = XorImportDecoder {
            string_keys: &[KEY],
            ..decoder(&bases, &catalog, &bootstrap)
        };
        let size = 2 * SCAN_BLOCK;
        let image = |rows: &[(&str, u64, i32)]| {
            let broken = xor_table(KEY, 0x100, "kernel32.dll", rows);
            let good = xor_table(KEY, 0x200, "kernel32.dll", &[("Beep", 0x10, 5)]);
            return noise(size, &[(0x100, broken), (0x200, good)]);
        };
        let module = ModuleScan::new("kernel32.dll", 0x1000);
        let outside = size as u64 - 7;
        for (row, reason) in [
            (("Sleep", outside, 6), "a slot is outside the image"),
            (("#0", 0x18, 6), "an ordinal is out of range"),
            (("caf\u{e9}", 0x18, 6), "a name is not readable"),
        ] {
            let image = image(&[("Sleep", 0x20, 5), row]);
            let table = decoder.read_table(&image, &module, KEY, 0x100);
            assert_eq!(table.records.len(), 1);
            assert_eq!(table.end.unwrap_err().0, reason);
            let recovered = decoder.recover(&image).unwrap();
            assert_eq!(recovered.tables.len(), 1);
            assert_eq!(recovered.tables[0].rva, 0x200);
        }

        // An emulated process cannot have filled a slot for this export.
        let image = image(&[("Sleep", 0x20, 5), ("NoSuchExport", 0x18, 6)]);
        assert_eq!(decoder.recover(&image).unwrap().imports.len(), 3);
        let lookup = (1..=3)
            .map(|ordinal| ((0x1000, ExportKey::Ordinal(ordinal)), 0x5000 + ordinal))
            .collect();
        let emulated = XorImportDecoder {
            export_lookup: Some(&lookup),
            ..decoder
        };
        let recovered = emulated.recover(&image).unwrap();
        assert_eq!(recovered.tables.len(), 1);
        assert_eq!(recovered.imports[0].emu_address, 0x5001);
    }
}
