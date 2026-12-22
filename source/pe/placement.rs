use object::pe::{
    DllFlags, FileFlags, IMAGE_DIRECTORY_ENTRY_BASERELOC, IMAGE_DLLCHARACTERISTICS_DYNAMIC_BASE,
    IMAGE_DLLCHARACTERISTICS_HIGH_ENTROPY_VA, IMAGE_FILE_RELOCS_STRIPPED, IMAGE_REL_BASED_ABSOLUTE,
    IMAGE_REL_BASED_DIR64, IMAGE_REL_BASED_HIGHLOW,
};
use object::LittleEndian as LE;

use crate::binary::{read_u16, read_u32, read_u64, write_u32, write_u64};
use crate::error::{error, Result};
use crate::pe::{headers_mut, with_optional, word, OptionalHeaderMut, Pe};

const BLOCK_HEADER_SIZE: usize = 8;

impl Pe {
    /// Whether Windows picks another base for the image. It does so without a
    /// relocation directory too, unless the header says that it was removed.
    pub fn moves_freely(&self) -> bool {
        let dynamic =
            self.optional_header.dll_characteristics & IMAGE_DLLCHARACTERISTICS_DYNAMIC_BASE.0 != 0;
        return dynamic && self.characteristics & IMAGE_FILE_RELOCS_STRIPPED.0 == 0;
    }

    fn relocations(&self) -> Result<Vec<(u64, u16)>> {
        let directory = self.directory(IMAGE_DIRECTORY_ENTRY_BASERELOC)?;
        let mut relocations = Vec::new();
        if directory.size == 0 {
            return Ok(relocations);
        }
        let data = self.bytes_at(directory.virtual_address.into(), directory.size as usize)?;
        let mut offset = 0;
        while offset + BLOCK_HEADER_SIZE <= data.len() {
            let page = u64::from(read_u32(data, offset)?);
            let size = read_u32(data, offset + 4)? as usize;
            if size == 0 {
                break;
            }
            let entries = data
                .get(offset + BLOCK_HEADER_SIZE..offset + size)
                .ok_or_else(|| error("invalid relocation block"))?;
            for position in (0..entries.len() / 2).map(|index| 2 * index) {
                let entry = read_u16(entries, position)?;
                relocations.push((page + u64::from(entry & 0xFFF), entry >> 12));
            }
            offset += size;
        }
        return Ok(relocations);
    }

    /// The image as Windows maps it at `base`.
    pub fn rebased(&self, base: u64) -> Result<Pe> {
        let delta = base.wrapping_sub(self.optional_header.image_base);
        let mut data = self.data.to_vec();
        for (rva, kind) in self.relocations()? {
            if kind == IMAGE_REL_BASED_ABSOLUTE.0 {
                continue;
            } else if kind == IMAGE_REL_BASED_HIGHLOW.0 {
                let offset = self.file_offset(rva, 4)?;
                let value = u64::from(read_u32(&data, offset)?).wrapping_add(delta);
                write_u32(&mut data, offset, value & 0xFFFF_FFFF)?;
            } else if kind == IMAGE_REL_BASED_DIR64.0 {
                let offset = self.file_offset(rva, 8)?;
                let value = read_u64(&data, offset)?.wrapping_add(delta);
                write_u64(&mut data, offset, value)?;
            } else {
                return Err(error(format!("unsupported relocation type {}", kind)));
            }
        }
        match &mut headers_mut(&mut data)?.optional {
            OptionalHeaderMut::Bit32(optional) => optional.image_base.set(LE, word(base)?),
            OptionalHeaderMut::Bit64(optional) => optional.image_base.set(LE, base),
        }
        return Pe::load(data);
    }

    /// Ties a dump to the address it was taken at. Its pointers are relocated
    /// for that one and the relocation directory only covers the unpacker, so
    /// the dump cannot run at another.
    pub fn fix_base(&mut self) -> Result<()> {
        let mut headers = headers_mut(self.data_mut())?;
        let movable =
            IMAGE_DLLCHARACTERISTICS_DYNAMIC_BASE.0 | IMAGE_DLLCHARACTERISTICS_HIGH_ENTROPY_VA.0;
        with_optional!(&mut headers.optional, |optional| {
            let flags = optional.dll_characteristics.get(LE).0;
            optional
                .dll_characteristics
                .set(LE, DllFlags(flags & !movable));
        });
        let characteristics = headers.file.characteristics.get(LE).0;
        headers.file.characteristics.set(
            LE,
            FileFlags(characteristics | IMAGE_FILE_RELOCS_STRIPPED.0),
        );
        let directory = &mut headers.directories[IMAGE_DIRECTORY_ENTRY_BASERELOC];
        directory.virtual_address.set(LE, 0);
        directory.size.set(LE, 0);
        return Ok(());
    }

    pub fn set_entry_point(&mut self, rva: u32) -> Result<()> {
        let mut headers = headers_mut(self.data_mut())?;
        with_optional!(&mut headers.optional, |optional| {
            optional.address_of_entry_point.set(LE, rva)
        });
        self.optional_header.address_of_entry_point = rva;
        return Ok(());
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arch::{Arch, BIT32, BIT64};
    use crate::testing::image;

    const RELOCATED: u64 = 0x1010;

    /// An image with one pointer to itself and a relocation for it.
    fn movable(arch: &Arch, base: u64) -> Pe {
        let kind = if arch.bits == 64 { 10u16 } else { 3 };
        let mut block = Vec::new();
        block.extend(0x1000u32.to_le_bytes());
        block.extend(12u32.to_le_bytes());
        block.extend((kind << 12 | 0x10).to_le_bytes());
        block.extend(0u16.to_le_bytes());
        let mut code = vec![0u8; 0x20];
        arch.write_ptr(&mut code, 0x10, base + 0x1234).unwrap();
        let mut pe = image(
            arch,
            base,
            0x1000,
            &[(b".text", &code), (b".reloc", &block)],
        );
        let mut headers = headers_mut(pe.data_mut()).unwrap();
        with_optional!(&mut headers.optional, |optional| optional
            .dll_characteristics
            .set(LE, DllFlags(0x8160)));
        let directory = &mut headers.directories[IMAGE_DIRECTORY_ENTRY_BASERELOC];
        directory.virtual_address.set(LE, 0x2000);
        directory.size.set(LE, 12);
        return Pe::parse(pe.take_data()).unwrap();
    }

    #[test]
    fn moving_an_image_relocates_its_pointers() {
        for (arch, base) in [(&BIT64, 0x1_4000_0000), (&BIT32, 0x40_0000)] {
            let pe = movable(arch, base);
            assert!(pe.moves_freely());
            let moved = pe.rebased(arch.moved_image_base).unwrap();
            let pointer = moved.read_ptr(arch, RELOCATED).unwrap();
            assert_eq!(pointer, arch.moved_image_base + 0x1234);
            assert_eq!(moved.optional_header.image_base, arch.moved_image_base);
            assert_eq!(pe.read_ptr(arch, RELOCATED).unwrap(), base + 0x1234);
        }
    }

    #[test]
    fn a_fixed_image_stays() {
        let mut pe = movable(&BIT64, 0x1_4000_0000);
        pe.fix_base().unwrap();
        let fixed = Pe::parse(pe.take_data()).unwrap();
        assert!(!fixed.moves_freely());
        assert_eq!(fixed.optional_header.dll_characteristics, 0x8100);
        assert_eq!(
            fixed
                .directory(IMAGE_DIRECTORY_ENTRY_BASERELOC)
                .unwrap()
                .size,
            0
        );
    }

    #[test]
    fn unknown_relocations_are_refused() {
        let mut pe = movable(&BIT64, 0x1_4000_0000);
        let offset = pe.file_offset(0x2008, 2).unwrap();
        pe.data_mut()[offset + 1] = 0x50;
        assert!(pe.rebased(BIT64.moved_image_base).is_err());
    }

    #[test]
    fn the_entry_point_can_be_set() {
        for arch in [&BIT64, &BIT32] {
            let mut pe = movable(arch, 0x40_0000);
            pe.set_entry_point(0x1008).unwrap();
            let written = Pe::parse(pe.take_data()).unwrap();
            assert_eq!(written.optional_header.address_of_entry_point, 0x1008);
        }
    }
}
