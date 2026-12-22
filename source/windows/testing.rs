use std::rc::Rc;

use object::pe::{
    SectionFlags, IMAGE_DIRECTORY_ENTRY_EXPORT, IMAGE_DIRECTORY_ENTRY_IMPORT, IMAGE_FILE_DLL,
    IMAGE_FILE_EXECUTABLE_IMAGE,
};
use object::LittleEndian as LE;
use x86rc_emu::Engine;

use crate::arch::Arch;
use crate::binary::{write_u16, write_u32};
use crate::catalog::{Catalog, ExportRecord};
use crate::guest::{read_ptr, read_unicode_string};
use crate::pe::with_optional;
use crate::windows::{
    round_up, synthetic_headers, EXTRA_EMU_EXPORTS, HEADERS_SIZE, NTDLL, PAGE_SIZE,
    SYSTEM_EXPORT_MODULES,
};

/// The names, bases and paths in one of the loader's lists, found like a guest
/// finds them: 0 is the load order, 1 the memory order and 2 the order in which
/// modules were initialized.
pub fn listed_modules<D>(uc: &Engine<D>, arch: &Arch, list: u64) -> Vec<(String, u64, String)> {
    let pointer = |address: u64| read_ptr(uc, arch, address).unwrap();
    let text = |address: u64| read_unicode_string(uc, arch, address, 512).unwrap();
    let head = pointer(arch.peb_base + 3 * arch.ptr) + 8 + arch.ptr + 2 * list * arch.ptr;
    let mut modules = Vec::new();
    let mut node = pointer(head);
    while node != head {
        assert_eq!(pointer(pointer(node) + arch.ptr), node, "broken back link");
        assert!(modules.len() < 200, "the list does not end");
        let entry = node - 2 * list * arch.ptr;
        modules.push((
            text(entry + 11 * arch.ptr),
            pointer(entry + 6 * arch.ptr),
            text(entry + 9 * arch.ptr),
        ));
        node = pointer(node);
    }
    return modules;
}

const FILE_ALIGNMENT: u64 = 0x200;
const EXPORT_DIRECTORY: usize = 40;
const IMPORT_DESCRIPTOR: usize = 20;
const STUB: usize = 16;

/// A section of a test image. One without data is what a packer leaves of a
/// section it restores at run time.
pub struct Part {
    pub name: &'static str,
    pub size: u64,
    pub data: Vec<u8>,
    pub executable: bool,
}

impl Part {
    pub fn code(name: &'static str, data: Vec<u8>) -> Part {
        return Part {
            name,
            size: data.len() as u64,
            data,
            executable: true,
        };
    }

    pub fn data(name: &'static str, data: Vec<u8>) -> Part {
        return Part {
            executable: false,
            ..Part::code(name, data)
        };
    }
}

pub struct Image<'a> {
    pub arch: &'a Arch,
    pub base: u64,
    pub entry: u32,
    pub dll: bool,
    pub parts: Vec<Part>,
    pub directories: Vec<(usize, u32, u32)>,
}

impl Image<'_> {
    /// Builds the file. The sections follow each other from 0x1000 on.
    pub fn build(&self) -> Vec<u8> {
        let mut layout = Vec::new();
        let (mut address, mut pointer) = (PAGE_SIZE, HEADERS_SIZE);
        for part in &self.parts {
            let raw_size = round_up(part.data.len() as u64, FILE_ALIGNMENT);
            layout.push((address as u32, pointer as u32, raw_size as u32));
            address += round_up(part.size.max(1), PAGE_SIZE);
            pointer += raw_size;
        }
        let mut file = vec![0u8; pointer as usize];
        let mut kind = IMAGE_FILE_EXECUTABLE_IMAGE.0;
        if self.dll {
            kind |= IMAGE_FILE_DLL.0;
        }
        let count = self.parts.len() as u16;
        let place = (self.base, address);
        let headers = synthetic_headers(&mut file, self.arch, count, kind, place).unwrap();
        with_optional!(headers.optional, |optional| {
            optional.address_of_entry_point.set(LE, self.entry);
            optional.section_alignment.set(LE, PAGE_SIZE as u32);
            optional.file_alignment.set(LE, FILE_ALIGNMENT as u32);
        });
        for (index, rva, size) in &self.directories {
            headers.directories[*index].virtual_address.set(LE, *rva);
            headers.directories[*index].size.set(LE, *size);
        }
        for ((part, header), place) in self.parts.iter().zip(headers.sections).zip(&layout) {
            header.name[..part.name.len()].copy_from_slice(part.name.as_bytes());
            header.virtual_size.set(LE, part.size as u32);
            header.virtual_address.set(LE, place.0);
            header.pointer_to_raw_data.set(LE, place.1);
            header.size_of_raw_data.set(LE, place.2);
            let flags = if part.executable {
                0x6000_0020
            } else {
                0xC000_0040
            };
            header.characteristics.set(LE, SectionFlags(flags));
        }
        for (part, place) in self.parts.iter().zip(&layout) {
            file[place.1 as usize..][..part.data.len()].copy_from_slice(&part.data);
        }
        return file;
    }
}

/// The content of an import section at `rva`, which starts with the address
/// table, and its directory.
pub fn imports(arch: &Arch, rva: u32, dll: &str, names: &[&str]) -> (Vec<u8>, (usize, u32, u32)) {
    let table = (names.len() + 1) * arch.ptr_len();
    let mut data = vec![0u8; 2 * table + 2 * IMPORT_DESCRIPTOR];
    for (index, name) in names.iter().enumerate() {
        let hint = u64::from(rva) + data.len() as u64;
        for start in [0, table] {
            arch.write_ptr(&mut data, start + index * arch.ptr_len(), hint)
                .unwrap();
        }
        data.extend_from_slice(&[0, 0]);
        data.extend_from_slice(name.as_bytes());
        data.extend_from_slice(if name.len() % 2 == 0 { &[0, 0] } else { &[0] });
    }
    let descriptor = 2 * table;
    let name = u64::from(rva) + data.len() as u64;
    data.extend_from_slice(dll.as_bytes());
    data.push(0);
    write_u32(&mut data, descriptor, u64::from(rva) + table as u64).unwrap();
    write_u32(&mut data, descriptor + 12, name).unwrap();
    write_u32(&mut data, descriptor + 16, rva.into()).unwrap();
    let size = 2 * IMPORT_DESCRIPTOR as u32;
    let directory = (IMAGE_DIRECTORY_ENTRY_IMPORT, rva + descriptor as u32, size);
    return (data, directory);
}

/// The content of an export section at `rva`, whose functions follow the
/// directory, and its directory.
pub fn exports(rva: u32, names: &[&str]) -> (Vec<u8>, (usize, u32, u32)) {
    let functions = EXPORT_DIRECTORY;
    let pointers = functions + 4 * names.len();
    let ordinals = pointers + 4 * names.len();
    let mut data = vec![0u8; ordinals + 2 * names.len()];
    for (index, name) in names.iter().enumerate() {
        let address = u64::from(rva) + data.len() as u64;
        write_u32(&mut data, pointers + 4 * index, address).unwrap();
        write_u16(&mut data, ordinals + 2 * index, index as u64).unwrap();
        data.extend_from_slice(name.as_bytes());
        data.push(0);
    }
    let size = data.len();
    let code = size.next_multiple_of(STUB);
    data.resize(code + STUB * names.len(), 0xC3);
    for index in 0..names.len() {
        let address = u64::from(rva) + (code + STUB * index) as u64;
        write_u32(&mut data, functions + 4 * index, address).unwrap();
    }
    for (offset, value) in [
        (16, 1),
        (20, names.len() as u64),
        (24, names.len() as u64),
        (28, u64::from(rva) + functions as u64),
        (32, u64::from(rva) + pointers as u64),
        (36, u64::from(rva) + ordinals as u64),
    ] {
        write_u32(&mut data, offset, value).unwrap();
    }
    return (data, (IMAGE_DIRECTORY_ENTRY_EXPORT, rva, size as u32));
}

/// A catalog of the modules every process has. They export what the model
/// itself asks for, and kernel32 exports `kernel32` too.
pub fn catalog(arch: &'static Arch, kernel32: &[&str]) -> Catalog {
    let mut catalog = Catalog::empty(arch);
    for module in SYSTEM_EXPORT_MODULES {
        let mut names: Vec<String> = EXTRA_EMU_EXPORTS
            .iter()
            .filter(|(known, _)| *known == module)
            .flat_map(|(_, names)| names.iter().map(|name| name.to_string()))
            .collect();
        let mirrored: Vec<String> = names
            .iter()
            .filter_map(|name| name.strip_prefix("Nt").map(|rest| format!("Zw{}", rest)))
            .collect();
        names.extend(mirrored);
        if module == "kernel32.dll" {
            names.extend(kernel32.iter().map(|name| name.to_string()));
        }
        let records = names
            .iter()
            .enumerate()
            .map(|(index, name)| ExportRecord {
                name: Some(name.clone()),
                ordinal: index as u64 + 1,
                syscall: None,
            })
            .collect();
        catalog.modules.insert(module.to_string(), records);
        if module == NTDLL {
            let names: Vec<&str> = names.iter().map(String::as_str).collect();
            let (data, directory) = exports(PAGE_SIZE as u32, &names);
            let file = Image {
                arch,
                base: 0x1000_0000,
                entry: 0,
                dll: true,
                parts: vec![Part::code(".text", data)],
                directories: vec![directory],
            };
            catalog.ntdll_bytes = Rc::new(file.build());
        }
    }
    return catalog;
}
