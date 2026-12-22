use std::collections::{BTreeMap, BTreeSet, HashMap};

use serde::Serialize;

use crate::arch::Arch;
use crate::catalog::Catalog;
use crate::error::{error, Result};
use crate::imports::xor::{recover_keys, XorImportDecoder};
use crate::imports::{
    backend_for, import_slots, reconstruct_imports, unresolved_entries, EncodedImport,
    EncodedImports, EncodedMetadata, Entries, ImportRecord, ImportReport, Reconstruction, Symbol,
    UnresolvedEntry,
};
use crate::pe::Pe;
use crate::report::Hex;

#[derive(Serialize)]
struct EncodedSlot {
    emu_address: Hex,
    record_rva: Hex,
    table_rva: Hex,
    encoding: &'static str,
}

#[derive(Serialize)]
struct SlotEntry {
    slot_rva: Hex,
    file_offset: Hex,
    old_value: Hex,
    new_value: Hex,
    key: i32,
    thunk_va: Hex,
    slot_va: Hex,
    #[serde(flatten)]
    encoded: Option<EncodedSlot>,
}

#[derive(Serialize)]
struct StaticImport {
    symbol: Symbol,
    iat_rva: Hex,
    iat_va: Hex,
    slots: Vec<SlotEntry>,
}

#[derive(Serialize)]
struct TableEntry {
    end_rva: Hex,
    string_key: u32,
}

#[derive(Serialize)]
struct StaticModule {
    tables: Entries<TableEntry>,
    imports: Vec<StaticImport>,
}

#[derive(Serialize)]
pub struct StaticMetadata {
    image_base: Hex,
    imports: Entries<StaticModule>,
    unresolved_calls: Vec<UnresolvedEntry>,
}

pub fn find_static_imports(
    pe: &Pe,
    catalog: &Catalog,
    arch: &'static Arch,
) -> Result<EncodedImports> {
    let mut modules: BTreeSet<&str> = catalog.module_names().collect();
    for name in catalog.api_sets.keys() {
        if catalog.exports(name).is_ok() {
            modules.insert(name);
        }
    }
    // Nothing is mapped, so only the names count.
    let module_bases: BTreeMap<String, u64> = modules
        .into_iter()
        .map(|name| (name.to_string(), 0))
        .collect();
    let slots = import_slots(pe)?;
    let bootstrap_modules: BTreeSet<&str> = slots.iter().map(|(_, key)| key.0.as_str()).collect();
    let keys = recover_keys(&pe.data);
    let decoder = XorImportDecoder {
        image_base: pe.optional_header.image_base,
        module_bases: &module_bases,
        export_lookup: None,
        catalog,
        string_keys: &keys,
        bootstrap_modules: &bootstrap_modules,
        arch,
        require_initialized: false,
    };
    return decoder.recover(&pe.memory_image()?);
}

pub fn recover_static_imports(
    mut pe: Pe,
    arch: &'static Arch,
    recovered: &EncodedImports,
) -> Result<(Pe, Reconstruction)> {
    let base = pe.optional_header.image_base;
    let bootstrap_iat: Vec<ImportRecord> = import_slots(&pe)?
        .iter()
        .map(|(slot, key)| ImportRecord::from_key(key, slot, None))
        .collect();
    let ranges: Vec<(u64, u64)> = pe
        .sections
        .iter()
        .map(|section| (u64::from(section.virtual_address), section.end_rva()))
        .collect();
    let mut encoded_imports: Vec<EncodedImport> = Vec::with_capacity(recovered.imports.len());
    let mut occupied_end = 0u64;
    for record in &recovered.imports {
        let slot = record.slot_rva;
        let slot_end = slot + arch.ptr;
        let in_metadata = recovered
            .tables
            .iter()
            .any(|table| table.rva < slot_end && slot < table.end_rva);
        if in_metadata || slot < occupied_end {
            return Err(error("import slots overlap each other or table metadata"));
        }
        occupied_end = slot_end;
        let offset = pe.file_offset(slot, arch.ptr)?;
        let value = arch.sub_key(record.emu_address, record.key);
        arch.write_ptr(pe.data_mut(), offset, value)?;
        let mut patched = record.clone();
        patched.encoded_value = value;
        encoded_imports.push(patched);
    }
    let evidence = ImportReport {
        image_base: base,
        bootstrap_iat,
        resolved_imports: Vec::new(),
        recovered_iat: Vec::new(),
        encoded_imports,
        stand_ins: Vec::new(),
    };
    let (rebuilt, reconstruction) =
        reconstruct_imports(backend_for(arch), pe, &evidence, &ranges, None)?;
    return Ok((rebuilt, reconstruction));
}

pub fn static_import_metadata(
    pe: &Pe,
    recovered: &EncodedImports,
    reconstruction: &Reconstruction,
) -> Result<StaticMetadata> {
    let base = pe.optional_header.image_base;
    let records: HashMap<u64, &EncodedImport> = recovered
        .imports
        .iter()
        .map(|record| (record.slot_rva, record))
        .collect();
    let mut slots: HashMap<u64, Vec<(u64, SlotEntry)>> = HashMap::new();
    for patch in reconstruction
        .plain_slot_patches
        .iter()
        .chain(&reconstruction.encoded_slot_patches)
    {
        let record = records.get(&patch.slot_rva);
        let encoded = match record {
            Some(record) => {
                let EncodedMetadata::Xor { table_rva } = record.metadata else {
                    return Err(error("static import metadata is not xor encoded"));
                };
                Some(EncodedSlot {
                    emu_address: Hex(record.emu_address),
                    record_rva: Hex(record.record_rva),
                    table_rva: Hex(table_rva),
                    encoding: "subtract_signed_i32",
                })
            }
            None => None,
        };
        let slot = SlotEntry {
            slot_rva: Hex(patch.slot_rva),
            file_offset: Hex(patch.file_offset as u64),
            old_value: Hex(record.map_or(patch.old_value, |record| record.encoded_value)),
            new_value: Hex(patch.new_value),
            key: patch.key,
            thunk_va: Hex(patch.thunk_va),
            slot_va: Hex(base + patch.slot_rva),
            encoded,
        };
        slots
            .entry(patch.iat_va)
            .or_default()
            .push((patch.slot_rva, slot));
    }
    let mut sorted_slots: Vec<_> = import_slots(pe)?
        .iter()
        .map(|(rva, key)| (rva, key.clone()))
        .collect();
    sorted_slots.sort_by_key(|(rva, _)| *rva);
    let mut modules: Vec<(String, StaticModule)> = Vec::new();
    let mut positions: HashMap<String, usize> = HashMap::new();
    for (rva, (module, symbol)) in sorted_slots {
        let position = *positions.entry(module.clone()).or_insert_with(|| {
            let empty = StaticModule {
                tables: Entries(Vec::new()),
                imports: Vec::new(),
            };
            modules.push((module, empty));
            return modules.len() - 1;
        });
        let mut matched = slots.remove(&(base + rva)).unwrap_or_default();
        matched.sort_by_key(|(slot_rva, _)| *slot_rva);
        modules[position].1.imports.push(StaticImport {
            symbol,
            iat_rva: Hex(rva),
            iat_va: Hex(base + rva),
            slots: matched.into_iter().map(|(_, slot)| slot).collect(),
        });
    }
    for table in &recovered.tables {
        let position = *positions
            .get(&table.module)
            .ok_or_else(|| error(format!("unknown module {}", table.module)))?;
        modules[position].1.tables.0.push((
            Hex(table.rva).to_string(),
            TableEntry {
                end_rva: Hex(table.end_rva),
                string_key: table.string_key,
            },
        ));
    }
    return Ok(StaticMetadata {
        image_base: Hex(base),
        imports: Entries(modules),
        unresolved_calls: unresolved_entries(reconstruction),
    });
}

#[cfg(test)]
mod tests {
    use object::pe::IMAGE_DIRECTORY_ENTRY_SECURITY;
    use object::LittleEndian as LE;
    use serde_json::json;

    use super::*;
    use crate::arch::{BIT32, BIT64};
    use crate::imports::UnresolvedCall;
    use crate::pe::headers_mut;
    use crate::testing::{catalog, xor_table, xor_text, PeBuilder, DATA};

    const KEY: u32 = 0x1D10_2819;
    const KERNEL32: (&str, &[&str]) = ("kernel32.dll", &["Beep", "GetTickCount", "Sleep"]);

    /// An image whose first section holds the slots and whose second one
    /// holds the encrypted tables, as made by `tables` for its address.
    fn protected(arch: &'static Arch, tables: impl Fn(u64, u64) -> Vec<u8>) -> Pe {
        let mut builder = PeBuilder::new(arch);
        let slots = builder.section(".data", DATA, &[0xCC; 0x100]);
        let content = tables(builder.next_rva(), slots);
        builder.section(".vmp0", DATA, &content);
        builder.imports(true, &[("KERNEL32.dll", &["Beep"])]);
        return Pe::parse(builder.build()).unwrap();
    }

    fn imports(recovered: &EncodedImports) -> Vec<String> {
        return recovered
            .imports
            .iter()
            .map(|record| format!("{}!{}", record.module, record.symbol))
            .collect();
    }

    #[test]
    fn imports_outside_the_catalog_are_kept() {
        for arch in [&BIT64, &BIT32] {
            let catalog = catalog(arch, &[KERNEL32]);
            let pe = protected(arch, |rva, slots| {
                let vendor = [("vendor_open", slots, 1), ("#9", slots + 8, 2)];
                let system = [("Sleep", slots + 16, 3), ("NoSuchExport", slots + 24, 4)];
                let mut content = xor_text(KEY, "NtQueryInformationProcess");
                for (module, rows) in [("Vendor.dll", vendor), ("KERNEL32.dll", system)] {
                    let table = xor_table(KEY, rva + content.len() as u64, module, &rows);
                    content.extend(table);
                }
                content
            });
            let recovered = find_static_imports(&pe, &catalog, arch).unwrap();
            let expected = [
                "vendor.dll!vendor_open",
                "vendor.dll!ordinal_9",
                "kernel32.dll!Sleep",
                "kernel32.dll!NoSuchExport",
            ];
            assert_eq!(imports(&recovered), expected);
            let (rebuilt, mut reconstruction) =
                recover_static_imports(pe, arch, &recovered).unwrap();
            assert_eq!(reconstruction.import_count, 5);
            reconstruction.unresolved_calls.push(UnresolvedCall {
                rva: 0x1010,
                target_rva: None,
            });
            let metadata = static_import_metadata(&rebuilt, &recovered, &reconstruction).unwrap();
            let metadata = serde_json::to_value(metadata).unwrap();
            assert!(metadata["image_base"].is_string());
            let vendor = &metadata["imports"]["vendor.dll"]["imports"];
            assert_eq!(vendor.as_array().unwrap().len(), 2);
            let unresolved = json!([{ "rva": "0x1010", "target_rva": null }]);
            assert_eq!(metadata["unresolved_calls"], unresolved);
        }
    }

    #[test]
    fn data_behind_the_sections_is_repeated_at_the_end() {
        for arch in [&BIT64, &BIT32] {
            let catalog = catalog(arch, &[KERNEL32]);
            let pe = protected(arch, |rva, slots| {
                let query = xor_text(KEY, "NtQueryInformationProcess");
                let rows = [("Sleep", slots, 1)];
                let table = xor_table(KEY, rva + query.len() as u64, "KERNEL32.dll", &rows);
                [query, table].concat()
            });
            let end = pe.data.len();
            let certificate = [&[24, 0, 0, 0, 0, 2, 2, 0][..], &[0x30; 16]].concat();
            for (data, signature) in [
                (b"an archive".to_vec(), (0, 0)),
                (
                    [b"an archive......", &certificate[..]].concat(),
                    (end + 16, 24),
                ),
                (certificate.clone(), (end, 24)),
            ] {
                let mut file = pe.data.to_vec();
                file.extend_from_slice(&data);
                let headers = headers_mut(&mut file).unwrap();
                let directory = &mut headers.directories[IMAGE_DIRECTORY_ENTRY_SECURITY];
                directory.virtual_address.set(LE, signature.0 as u32);
                directory.size.set(LE, signature.1);
                let signed = Pe::parse(file).unwrap();
                let overlay = signed.overlay();
                let recovered = find_static_imports(&signed, &catalog, arch).unwrap();
                let (rebuilt, _) = recover_static_imports(signed, arch, &recovered).unwrap();
                assert_eq!(rebuilt.overlay(), overlay);
                assert_eq!(
                    rebuilt
                        .directory(IMAGE_DIRECTORY_ENTRY_SECURITY)
                        .unwrap()
                        .size,
                    0
                );
                if overlay.is_empty() {
                    // The last section grew in place, over the signature.
                    let sections = rebuilt.sections.iter().zip(&pe.sections);
                    for (section, before) in sections {
                        assert_eq!(section.pointer_to_raw_data, before.pointer_to_raw_data);
                    }
                } else {
                    assert_eq!(rebuilt.data[end..end + overlay.len()], overlay);
                }
            }
        }
    }

    #[test]
    fn made_up_addresses_fit_a_pointer() {
        for arch in [&BIT64, &BIT32] {
            let mut catalog = catalog(arch, &[KERNEL32]);
            for index in 0..2000 {
                let module = format!("a{}.dll", index);
                catalog.modules.insert(module, Vec::new());
            }
            let pe = protected(arch, |rva, slots| {
                let query = xor_text(KEY, "NtQueryInformationProcess");
                let rows = [("GetTickCount", slots, 0x1234), ("#3", slots + 8, -0x77)];
                let table = xor_table(KEY, rva + query.len() as u64, "KERNEL32.dll", &rows);
                [query, table].concat()
            });
            let recovered = find_static_imports(&pe, &catalog, arch).unwrap();
            let expected = ["kernel32.dll!GetTickCount", "kernel32.dll!ordinal_3"];
            assert_eq!(imports(&recovered), expected);
            assert_ne!(
                recovered.imports[0].emu_address,
                recovered.imports[1].emu_address
            );
            let (rebuilt, reconstruction) = recover_static_imports(pe, arch, &recovered).unwrap();
            assert_eq!(reconstruction.import_count, 3);
            assert!(static_import_metadata(&rebuilt, &recovered, &reconstruction).is_ok());
        }
    }
}
