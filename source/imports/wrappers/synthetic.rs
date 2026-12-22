//! Small images put together by hand for tests: a code section with call
//! sites, a packer section with wrappers and slots, and a data section.

use std::rc::Rc;

use object::pe::{
    FileFlags, ImageDosHeader, ImageFileHeader, Machine, IMAGE_DIRECTORY_ENTRY_EXCEPTION,
    IMAGE_DOS_SIGNATURE, IMAGE_NT_SIGNATURE, IMAGE_NUMBEROF_DIRECTORY_ENTRIES, IMAGE_SCN_CNT_CODE,
    IMAGE_SCN_CNT_INITIALIZED_DATA, IMAGE_SCN_MEM_EXECUTE, IMAGE_SCN_MEM_READ, IMAGE_SCN_MEM_WRITE,
};
use object::LittleEndian as LE;

use crate::arch::Arch;
use crate::binary::write_u32;
use crate::imports::{ImportTarget, Symbol, Targets};
use crate::pe::{headers_mut, pod_mut, with_optional, OptionalHeaderMut, Pe};

pub const CODE: u64 = 0x1000;
pub const PACKER: u64 = 0x2000;
pub const DATA: u64 = 0x4000;
const SIZE: u64 = 0x5000;
const NT_HEADERS: usize = 0x80;
const HEADERS_SIZE: u32 = 0x400;
const EXCEPTIONS: u64 = DATA + 0xC00;
const BREAKPOINT: u8 = 0xCC;

/// File offsets equal addresses, so that tests only deal with one of them.
pub struct Image {
    pub arch: &'static Arch,
    pub base: u64,
    data: Vec<u8>,
}

impl Image {
    pub fn new(arch: &'static Arch) -> Image {
        let base = if arch.bits == 64 {
            0x1_4000_0000
        } else {
            0x40_0000
        };
        let mut data = vec![0; SIZE as usize];
        data[CODE as usize..DATA as usize].fill(BREAKPOINT);
        let dos = pod_mut::<ImageDosHeader>(&mut data, 0).unwrap();
        dos.e_magic.set(LE, IMAGE_DOS_SIGNATURE);
        dos.e_lfanew.set(LE, NT_HEADERS as u32);
        write_u32(&mut data, NT_HEADERS, IMAGE_NT_SIGNATURE.into()).unwrap();
        let file = pod_mut::<ImageFileHeader>(&mut data, NT_HEADERS + 4).unwrap();
        file.machine.set(LE, Machine(arch.machine));
        file.number_of_sections.set(LE, 3);
        file.size_of_optional_header.set(LE, arch.optional_size);
        file.characteristics.set(LE, FileFlags(0x22));
        let mut headers = headers_mut(&mut data).unwrap();
        with_optional!(&mut headers.optional, |optional| {
            optional.magic.set(LE, arch.magic);
            optional.section_alignment.set(LE, 0x1000);
            optional.file_alignment.set(LE, 0x200);
            optional.size_of_image.set(LE, SIZE as u32);
            optional.size_of_headers.set(LE, HEADERS_SIZE);
            optional
                .number_of_rva_and_sizes
                .set(LE, IMAGE_NUMBEROF_DIRECTORY_ENTRIES as u32);
        });
        match &mut headers.optional {
            OptionalHeaderMut::Bit32(optional) => optional.image_base.set(LE, base as u32),
            OptionalHeaderMut::Bit64(optional) => optional.image_base.set(LE, base),
        }
        let code = IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_EXECUTE | IMAGE_SCN_MEM_READ;
        let writable = IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_WRITE;
        let layout = [
            (b".text\0\0\0", CODE, PACKER, code),
            (b".packer\0", PACKER, DATA, code),
            (b".data\0\0\0", DATA, SIZE, writable),
        ];
        for (section, (name, start, end, flags)) in headers.sections.iter_mut().zip(layout) {
            section.name = *name;
            section.virtual_address.set(LE, start as u32);
            section.virtual_size.set(LE, (end - start) as u32);
            section.pointer_to_raw_data.set(LE, start as u32);
            section.size_of_raw_data.set(LE, (end - start) as u32);
            section.characteristics.set(LE, flags);
        }
        return Image { arch, base, data };
    }

    /// Writes the parts one after the other and returns the address behind.
    pub fn put(&mut self, rva: u64, parts: &[&[u8]]) -> u64 {
        let bytes = parts.concat();
        let start = rva as usize;
        self.data[start..start + bytes.len()].copy_from_slice(&bytes);
        return rva + bytes.len() as u64;
    }

    pub fn put_pointer(&mut self, rva: u64, value: u64) {
        let arch = self.arch;
        arch.write_ptr(&mut self.data, rva as usize, value).unwrap();
    }

    /// Lists functions in an exception directory, by start and end.
    pub fn put_functions(&mut self, functions: &[(u64, u64)]) {
        let rows: Vec<u8> = functions
            .iter()
            .flat_map(|&(start, end)| [start as u32, end as u32, EXCEPTIONS as u32])
            .flat_map(u32::to_le_bytes)
            .collect();
        self.put(EXCEPTIONS, &[&rows]);
        let headers = headers_mut(&mut self.data).unwrap();
        let directory = &mut headers.directories[IMAGE_DIRECTORY_ENTRY_EXCEPTION];
        directory.virtual_address.set(LE, EXCEPTIONS as u32);
        directory.size.set(LE, rows.len() as u32);
    }

    pub fn pe(&self) -> Pe {
        return Pe::parse(self.data.clone()).unwrap();
    }

    /// `mov eax, [address]` with the accumulator as wide as a pointer.
    pub fn load(&self, from: u64, address: u64) -> Vec<u8> {
        if self.arch.bits == 32 {
            return [&[0xA1][..], &((self.base + address) as u32).to_le_bytes()].concat();
        }
        return [&[0x48, 0x8B, 0x05][..], &relative(from + 7, address)].concat();
    }

    /// `jmp [address]`
    pub fn jump_through(&self, from: u64, address: u64) -> Vec<u8> {
        if self.arch.bits == 32 {
            return [
                &[0xFF, 0x25][..],
                &((self.base + address) as u32).to_le_bytes(),
            ]
            .concat();
        }
        return [&[0xFF, 0x25][..], &relative(from + 6, address)].concat();
    }

    /// Adds the prefix which makes an operation on the stack 64 bits wide,
    /// and the offset of the second pointer on it where asked for.
    fn wide(&self, operation: &[u8], second: bool) -> Vec<u8> {
        let mut bytes = Vec::new();
        if self.arch.bits == 64 {
            bytes.push(0x48);
        }
        bytes.extend_from_slice(operation);
        if second {
            bytes.push(self.arch.ptr as u8);
        }
        return bytes;
    }

    /// Puts the wrapper of a `call` and one more byte, which goes on to the
    /// address in `slot` and lets that return behind the extra byte.
    pub fn put_call_wrapper(&mut self, rva: u64, slot: u64) {
        self.put_decoding_call_wrapper(rva, slot, 0);
    }

    /// The same for a slot which holds the address without the key.
    pub fn put_decoding_call_wrapper(&mut self, rva: u64, slot: u64, key: i32) {
        let read_return = self.wide(&[0x8B, 0x44, 0x24], true);
        let skip_byte = self.wide(&[0x8D, 0x40, 0x01], false);
        let write_return = self.wide(&[0x89, 0x44, 0x24], true);
        let add_key = [self.wide(&[0x8D, 0x80], false), key.to_le_bytes().to_vec()].concat();
        let exchange = self.wide(&[0x87, 0x04, 0x24], false);
        let next = self.put(rva, &[&[0x50], &read_return, &skip_byte, &write_return]);
        let load = self.load(next, slot);
        self.put(next, &[&load, &add_key, &exchange, &[0xC3]]);
    }

    /// Puts the wrapper of a jump, which drops the return address of the
    /// `call` leading to it.
    pub fn put_jump_wrapper(&mut self, rva: u64, slot: u64) {
        let next = self.put(rva, &[&[0x50]]);
        let load = self.load(next, slot);
        let exchange = self.wide(&[0x87, 0x44, 0x24], true);
        self.put(next, &[&load, &exchange, &[0x58, 0xC3]]);
    }
}

fn relative(next: u64, target: u64) -> [u8; 4] {
    return (target as i64 - next as i64)
        .try_into()
        .map(i32::to_le_bytes)
        .unwrap();
}

/// `call target`
pub fn call(from: u64, target: u64) -> Vec<u8> {
    return [&[0xE8][..], &relative(from + 5, target)].concat();
}

/// The address the emulated module uses for the import with this number.
pub fn api(arch: &Arch, number: u64) -> u64 {
    return arch.emu_module_base + 0x4_0000 + number * 0x10;
}

pub fn api_name(number: u64) -> Symbol {
    return Symbol::Name(format!("Function{}", number));
}

pub fn api_targets(arch: &Arch, numbers: &[u64]) -> Targets {
    return numbers
        .iter()
        .map(|&number| {
            let key = ("library.dll".to_string(), api_name(number));
            let target = ImportTarget { key, handler: None };
            (api(arch, number), Rc::new(target))
        })
        .collect();
}
