use object::pe::IMAGE_DIRECTORY_ENTRY_IMPORT;

use crate::arch::Arch;
use crate::binary::{ascii_lossy, clamped_slice, read_u32, write_u32};
use crate::error::{error, Result};
use crate::imports::rebuild::{
    extend_import_storage, prepare_import_storage, IMPORT_STORAGE_CHARACTERISTICS,
};
use crate::pe::{headers_mut, Pe, IMPORT_DESCRIPTOR_SIZE};
use crate::windows::{normalize_module_name, PAGE_SIZE};

const LIBRARY_NAME_LIMIT: u64 = 256;

/// The slots of a library that has no lookup table, relative to the image, and
/// what they hold.
pub struct AddressTable {
    pub library: String,
    pub slots: Vec<(u64, u64)>,
}

/// Reads the import tables without a lookup table from an image in memory.
/// Their names are gone once a loader has filled the slots.
pub fn address_tables(image: &[u8], arch: &Arch) -> Vec<AddressTable> {
    let mut tables = Vec::new();
    let headers = clamped_slice(image, 0, PAGE_SIZE).to_vec();
    let directory = Pe::load(headers).and_then(|pe| pe.directory(IMAGE_DIRECTORY_ENTRY_IMPORT));
    let Ok(directory) = directory else {
        return tables;
    };
    let field = |rva: u64| u64::from(read_u32(image, rva as usize).unwrap_or(0));
    let mut descriptor = u64::from(directory.virtual_address);
    while descriptor != 0 && field(descriptor + 12) != 0 {
        let (lookup, name, first) = (
            field(descriptor),
            field(descriptor + 12),
            field(descriptor + 16),
        );
        descriptor += IMPORT_DESCRIPTOR_SIZE;
        if lookup != 0 || first == 0 {
            continue;
        }
        let library = clamped_slice(image, name, LIBRARY_NAME_LIMIT);
        let library = library.split(|byte| *byte == 0).next().unwrap_or_default();
        let slots = (first..)
            .step_by(arch.ptr_len())
            .map_while(|slot| Some((slot, arch.read_ptr(image, slot as usize).ok()?)))
            .take_while(|(_, value)| *value != 0)
            .collect();
        tables.push(AddressTable {
            library: normalize_module_name(&ascii_lossy(library)),
            slots,
        });
    }
    return tables;
}

/// Gives the descriptors of a dump that have no lookup table the one that their
/// address table was in the file. In the dump it holds addresses.
pub fn preserve_import_lookups(dumped: Pe, original: &Pe, arch: &Arch) -> Result<Pe> {
    let descriptors: Vec<_> = original
        .imports()?
        .into_iter()
        .filter(|descriptor| descriptor.original_first_thunk == 0)
        .collect();
    if descriptors.is_empty() {
        return Ok(dumped);
    }
    if dumped.optional_header.image_base != original.optional_header.image_base {
        return Err(error("import image base differs"));
    }
    if dumped.directory(IMAGE_DIRECTORY_ENTRY_IMPORT)?.virtual_address
        != original.directory(IMAGE_DIRECTORY_ENTRY_IMPORT)?.virtual_address
    {
        return Err(error("import directory differs"));
    }
    let mut lookups: Vec<(u64, &[u8])> = Vec::new();
    for descriptor in descriptors {
        let offset = dumped.file_offset(descriptor.rva, IMPORT_DESCRIPTOR_SIZE)?;
        let name = read_u32(&dumped.data, offset + 12)?;
        let first_thunk = read_u32(&dumped.data, offset + 16)?;
        if (name, first_thunk) != (descriptor.name, descriptor.first_thunk) {
            return Err(error("import descriptor differs"));
        }
        if read_u32(&dumped.data, offset)? != 0 {
            continue;
        }
        let size = (descriptor.imports.len() + 1) * arch.ptr_len();
        let lookup = original.bytes_at(u64::from(descriptor.first_thunk), size)?;
        if arch.read_ptr(lookup, size - arch.ptr_len())? != 0 {
            return Err(error("original import lookup truncated"));
        }
        lookups.push((descriptor.rva, lookup));
    }
    if lookups.is_empty() {
        return Ok(dumped);
    }
    let (mut pe, storage) = prepare_import_storage(dumped)?;
    let mut output = pe.take_data();
    let mut content: Vec<u8> = Vec::new();
    for (rva, lookup) in lookups {
        let offset = pe.file_offset(rva, IMPORT_DESCRIPTOR_SIZE)?;
        write_u32(
            &mut output,
            offset,
            storage.payload_rva + content.len() as u64,
        )?;
        content.extend_from_slice(lookup);
    }
    extend_import_storage(
        &mut output,
        &pe,
        &storage,
        &content,
        IMPORT_STORAGE_CHARACTERISTICS,
    )?;
    headers_mut(&mut output)?.clear_checksum();
    return Pe::parse(output);
}
