use std::collections::BTreeMap;
use std::ops::Range;

use x86rc_emu::{Engine, Error, Permission};

use crate::arch::Arch;
use crate::windows::constants::{
    MEM_COMMIT, MEM_DECOMMIT, MEM_MAPPED, MEM_PRIVATE, MEM_RELEASE, MEM_RESERVE, MEM_TOP_DOWN,
    STATUS_ACCESS_VIOLATION, STATUS_CONFLICTING_ADDRESSES, STATUS_FREE_VM_NOT_AT_BASE,
    STATUS_INVALID_PAGE_PROTECTION, STATUS_INVALID_PARAMETER, STATUS_INVALID_PARAMETER_4,
    STATUS_MEMORY_NOT_ALLOCATED, STATUS_NOT_COMMITTED, STATUS_NO_MEMORY, STATUS_SECTION_PROTECTION,
    STATUS_UNABLE_TO_DELETE_SECTION, STATUS_UNABLE_TO_FREE_VM,
};
use crate::windows::{round_down, round_up, PAGE_SIZE, REGION_ALIGNMENT};

const PROTECTIONS: [u32; 8] = [0x01, 0x02, 0x04, 0x04, 0x10, 0x20, 0x40, 0x40];
const ALLOCATION_TYPES: u32 = MEM_COMMIT | MEM_RESERVE | MEM_TOP_DOWN;
const PROTECTION_MASK: u32 = 0x6FF;
const PAGE_GUARD: u32 = 0x100;
const SECTION_FLAGS: u32 = 0x600;
const LOW_ADDRESS_BITS: u64 = 31;
const HIGH_ALLOCATION_FLOOR: u64 = 1 << 32;
/// Half a terabyte. A damaged program can ask for any size, and the emulator
/// needs memory for each page, even if it is only reserved.
const SIZE_LIMIT: u64 = 1 << 39;

#[derive(Debug)]
pub enum MemoryError {
    Status(u64),
    Emulator(Error),
}

impl MemoryError {
    pub fn status(self) -> u64 {
        return match self {
            MemoryError::Status(status) => status,
            MemoryError::Emulator(_) => STATUS_ACCESS_VIOLATION,
        };
    }
}

impl From<u64> for MemoryError {
    fn from(status: u64) -> MemoryError {
        return MemoryError::Status(status);
    }
}

impl From<Error> for MemoryError {
    fn from(error: Error) -> MemoryError {
        return MemoryError::Emulator(error);
    }
}

pub struct Allocation {
    pub size: u64,
    pub protection: u32,
    pub pages: Vec<u32>,
    pub kind: u32,
    pub section_protection: Option<u32>,
}

pub struct RegionInfo {
    pub base_address: u64,
    pub allocation_base: u64,
    pub allocation_protect: u32,
    pub region_size: u64,
    pub state: u32,
    pub protect: u32,
    pub kind: u32,
}

#[derive(Default)]
pub struct VirtualMemory {
    allocations: BTreeMap<u64, Allocation>,
    /// Space that smaller blocks leave free behind a larger one. The largest
    /// blocks of a loader are the images it maps, and an image that unpacks
    /// itself needs the space for its heap.
    pub room: u64,
}

/// The pages that a request to free memory of the block at `base` is about, as
/// their address and length. Without a size it is about the whole block.
pub fn freed_pages(
    (base, block_size): (u64, u64),
    (address, size): (u64, u64),
    flags: u32,
) -> Result<(u64, u64), MemoryError> {
    if flags != MEM_RELEASE && flags != MEM_DECOMMIT {
        return Err(MemoryError::Status(STATUS_INVALID_PARAMETER_4));
    }
    let start = round_down(address, PAGE_SIZE);
    if size == 0 {
        if start != base {
            return Err(MemoryError::Status(STATUS_FREE_VM_NOT_AT_BASE));
        }
        return Ok((base, block_size));
    }
    let end = round_up(address.saturating_add(size), PAGE_SIZE);
    if end > base + block_size {
        return Err(MemoryError::Status(STATUS_UNABLE_TO_FREE_VM));
    }
    return Ok((start, end - start));
}

/// Finds a free range between the `taken` ones, the lowest or the highest.
fn free_range(
    mut taken: Vec<(u64, u64)>,
    size: u64,
    (floor, limit): (u64, u64),
    top_down: bool,
) -> Option<u64> {
    taken.sort();
    let mut cursor = floor;
    let mut found = None;
    for (begin, next) in taken.into_iter().chain([(limit, 0)]) {
        let boundary = begin.min(limit);
        let base = if top_down {
            boundary
                .checked_sub(size)
                .map(|top| round_down(top, REGION_ALIGNMENT))
        } else {
            Some(round_up(cursor, REGION_ALIGNMENT))
        };
        let fitting = base.filter(|&base| {
            cursor < boundary && cursor <= base && base.saturating_add(size) <= boundary
        });
        found = if top_down {
            fitting.or(found)
        } else {
            found.or(fitting)
        };
        cursor = cursor.max(next);
    }
    return found;
}

impl VirtualMemory {
    pub fn permissions(protection: u32) -> Result<Permission, u64> {
        if protection & !PROTECTION_MASK != 0 || protection & PAGE_GUARD != 0 {
            return Err(STATUS_INVALID_PAGE_PROTECTION);
        }
        return PROTECTIONS
            .iter()
            .rposition(|&value| value == protection & 0xFF)
            .map(|permissions| Permission::from_bits(permissions as u32))
            .ok_or(STATUS_INVALID_PAGE_PROTECTION);
    }

    pub fn protection_of(permissions: u32) -> u32 {
        return PROTECTIONS[permissions as usize & 7];
    }

    /// What a page with these permissions allows on the processor, which can
    /// read whatever it can run.
    pub fn effective(permissions: Permission) -> Permission {
        if permissions.contains(Permission::EXEC) {
            return permissions | Permission::READ;
        }
        return permissions;
    }

    pub fn allocation(&self, address: u64) -> Option<(u64, &Allocation)> {
        let (&base, item) = self.allocations.range(..=address).next_back()?;
        return (address < base + item.size).then_some((base, item));
    }

    fn locate(
        &mut self,
        address: u64,
        missing: u64,
    ) -> Result<(u64, &mut Allocation), MemoryError> {
        let (&base, item) = self
            .allocations
            .range_mut(..=address)
            .next_back()
            .filter(|(base, item)| address < **base + item.size)
            .ok_or(MemoryError::Status(missing))?;
        return Ok((base, item));
    }

    fn span(
        base: u64,
        item: &Allocation,
        address: u64,
        size: u64,
    ) -> Result<(u64, Range<usize>), MemoryError> {
        let start = round_down(address, PAGE_SIZE);
        let end = if size != 0 {
            round_up(address.saturating_add(size), PAGE_SIZE)
        } else {
            base + item.size
        };
        if end > base + item.size {
            return Err(MemoryError::Status(STATUS_CONFLICTING_ADDRESSES));
        }
        let pages = ((start - base) / PAGE_SIZE) as usize..((end - base) / PAGE_SIZE) as usize;
        return Ok((start, pages));
    }

    pub fn add_view(&mut self, base: u64, size: u64, protection: u32, section_protection: u32) {
        self.allocations.insert(
            base,
            Allocation {
                size,
                protection,
                pages: vec![protection; (size / PAGE_SIZE) as usize],
                kind: MEM_MAPPED,
                section_protection: Some(section_protection),
            },
        );
    }

    pub fn remove_view(&mut self, base: u64) -> Option<Allocation> {
        return self.allocations.remove(&base);
    }

    pub fn is_view(&self, address: u64) -> bool {
        return self
            .allocation(address)
            .is_some_and(|(_, item)| item.section_protection.is_some());
    }

    pub fn address_limit(arch: &Arch, zero_bits: u64) -> u64 {
        if zero_bits == 0 {
            return arch.user_top;
        }
        return arch
            .user_top
            .min(1u64 << (32 - zero_bits.min(LOW_ADDRESS_BITS)));
    }

    /// Lowest address handed out when the caller lets the system choose.
    /// 64-bit processes get allocations above 4GB, as high-entropy ASLR does,
    /// which also keeps pointer truncation bugs from going unnoticed.
    fn allocation_floor(arch: &Arch, limit: u64) -> u64 {
        if arch.bits == 64 && limit > HIGH_ALLOCATION_FLOOR {
            return HIGH_ALLOCATION_FLOOR;
        }
        return REGION_ALIGNMENT;
    }

    pub fn overlaps_mapping<D>(uc: &Engine<D>, base: u64, size: u64) -> bool {
        return uc
            .mem_regions()
            .iter()
            .any(|region| base <= region.end && region.begin < base + size);
    }

    /// Chooses the address of a block or view that may go anywhere below
    /// `limit`. Where memory is scarce, the room behind others is used up.
    pub fn place<D>(
        &self,
        uc: &Engine<D>,
        arch: &Arch,
        size: u64,
        limit: u64,
        top_down: bool,
    ) -> Result<u64, MemoryError> {
        let bounds = (VirtualMemory::allocation_floor(arch, limit), limit);
        let mapped: Vec<(u64, u64)> = uc
            .mem_regions()
            .iter()
            .map(|region| (region.begin, region.end + 1))
            .collect();
        let rooms = self
            .allocations
            .iter()
            .filter(|(_, item)| item.size > size)
            .map(|(base, item)| (base + item.size, base + item.size + self.room));
        let taken = mapped.iter().copied().chain(rooms).collect();
        return free_range(taken, size.saturating_add(self.room), bounds, top_down)
            .or_else(|| free_range(mapped, size, bounds, top_down))
            .ok_or(MemoryError::Status(STATUS_NO_MEMORY));
    }

    #[allow(clippy::too_many_arguments)]
    pub fn allocate<D>(
        &mut self,
        uc: &mut Engine<D>,
        arch: &Arch,
        address: u64,
        size: u64,
        zero_bits: u64,
        flags: u32,
        protection: u32,
    ) -> Result<(u64, u64), MemoryError> {
        let permissions = VirtualMemory::permissions(protection)?;
        if size == 0
            || flags & !ALLOCATION_TYPES != 0
            || flags & (MEM_COMMIT | MEM_RESERVE) == 0
            || zero_bits > LOW_ADDRESS_BITS
        {
            return Err(MemoryError::Status(STATUS_INVALID_PARAMETER));
        }
        let limit = VirtualMemory::address_limit(arch, zero_bits);
        if address != 0 && flags & MEM_RESERVE == 0 {
            let (base, item) = self.locate(address, STATUS_CONFLICTING_ADDRESSES)?;
            let (start, pages) = VirtualMemory::span(base, item, address, size)?;
            if item.section_protection.is_some()
                && !VirtualMemory::permissions(item.protection)?.contains(permissions)
            {
                return Err(MemoryError::Status(STATUS_SECTION_PROTECTION));
            }
            // Pages that are committed already get the new protection too. One
            // change for the whole range keeps the emulator from splitting it.
            let length = pages.len() as u64 * PAGE_SIZE;
            uc.mem_protect(start, length, VirtualMemory::effective(permissions))?;
            item.pages[pages].fill(protection);
            return Ok((start, length));
        }
        let size = round_up(
            size.saturating_add(address & (REGION_ALIGNMENT - 1)),
            PAGE_SIZE,
        );
        if size > SIZE_LIMIT {
            return Err(MemoryError::Status(STATUS_NO_MEMORY));
        }
        let base = if address != 0 {
            let base = round_down(address, REGION_ALIGNMENT);
            if base < REGION_ALIGNMENT || base.saturating_add(size) > limit {
                return Err(MemoryError::Status(STATUS_NO_MEMORY));
            }
            if VirtualMemory::overlaps_mapping(uc, base, size) {
                return Err(MemoryError::Status(STATUS_CONFLICTING_ADDRESSES));
            }
            base
        } else {
            self.place(uc, arch, size, limit, flags & MEM_TOP_DOWN != 0)?
        };
        let (initial_permissions, initial_protection) = if flags & MEM_COMMIT != 0 {
            (VirtualMemory::effective(permissions), protection)
        } else {
            (Permission::NONE, 0)
        };
        uc.mem_map(base, size, initial_permissions)?;
        self.allocations.insert(
            base,
            Allocation {
                size,
                protection,
                pages: vec![initial_protection; (size / PAGE_SIZE) as usize],
                kind: MEM_PRIVATE,
                section_protection: None,
            },
        );
        return Ok((base, size));
    }

    pub fn free<D>(
        &mut self,
        uc: &mut Engine<D>,
        address: u64,
        size: u64,
        flags: u32,
    ) -> Result<(u64, u64), MemoryError> {
        let (base, item) = self.locate(address, STATUS_MEMORY_NOT_ALLOCATED)?;
        if item.section_protection.is_some() {
            return Err(MemoryError::Status(STATUS_UNABLE_TO_DELETE_SECTION));
        }
        let (start, length) = freed_pages((base, item.size), (address, size), flags)?;
        let first = ((start - base) / PAGE_SIZE) as usize;
        let pages = first..first + (length / PAGE_SIZE) as usize;
        if flags == MEM_RELEASE {
            uc.mem_unmap(start, length)?;
            self.release(base, pages);
            return Ok((start, length));
        }
        uc.mem_protect(start, length, Permission::NONE)?;
        let zeroes = [0u8; PAGE_SIZE as usize];
        for index in pages {
            uc.mem_write(base + index as u64 * PAGE_SIZE, &zeroes)?;
            item.pages[index] = 0;
        }
        return Ok((start, length));
    }

    /// Takes `pages` out of the block at `base`. What is left on either side of
    /// them is a block of its own from then on.
    fn release(&mut self, base: u64, pages: Range<usize>) {
        let Some(mut item) = self.allocations.remove(&base) else {
            return;
        };
        let after = item.pages.split_off(pages.end);
        item.pages.truncate(pages.start);
        let after_base = base + pages.end as u64 * PAGE_SIZE;
        for (start, pages) in [(base, item.pages), (after_base, after)] {
            if !pages.is_empty() {
                let size = pages.len() as u64 * PAGE_SIZE;
                self.allocations.insert(
                    start,
                    Allocation {
                        size,
                        pages,
                        ..item
                    },
                );
            }
        }
    }

    pub fn protect<D>(
        &mut self,
        uc: &mut Engine<D>,
        address: u64,
        size: u64,
        protection: u32,
    ) -> Result<(u64, u64, u32), MemoryError> {
        let permissions = VirtualMemory::permissions(protection)?;
        let (base, item) = self.locate(address, STATUS_INVALID_PARAMETER)?;
        if size == 0 {
            return Err(MemoryError::Status(STATUS_INVALID_PARAMETER));
        }
        let mut protection = protection;
        if let Some(section_protection) = item.section_protection {
            let allowed = VirtualMemory::permissions(section_protection)?;
            if !allowed.contains(permissions) {
                return Err(MemoryError::Status(STATUS_INVALID_PAGE_PROTECTION));
            }
            protection |= item.protection & SECTION_FLAGS;
        }
        let (start, pages) = VirtualMemory::span(base, item, address, size)?;
        if item.pages[pages.clone()].contains(&0) {
            return Err(MemoryError::Status(STATUS_NOT_COMMITTED));
        }
        let old = item.pages[pages.start];
        let length = pages.len() as u64 * PAGE_SIZE;
        uc.mem_protect(start, length, VirtualMemory::effective(permissions))?;
        item.pages[pages].fill(protection);
        return Ok((start, length, old));
    }

    pub fn query(&self, address: u64) -> Option<RegionInfo> {
        let (base, item) = self.allocation(address)?;
        let start = round_down(address, PAGE_SIZE);
        let first = ((start - base) / PAGE_SIZE) as usize;
        let protection = item.pages[first];
        let run = item.pages[first..]
            .iter()
            .take_while(|&&page| page == protection)
            .count();
        return Some(RegionInfo {
            base_address: start,
            allocation_base: base,
            allocation_protect: item.protection,
            region_size: run as u64 * PAGE_SIZE,
            state: if protection != 0 {
                MEM_COMMIT
            } else {
                MEM_RESERVE
            },
            protect: protection,
            kind: item.kind,
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arch::{BIT32, BIT64};
    use crate::windows::new_engine;

    const NEW: u32 = MEM_COMMIT | MEM_RESERVE;
    const ROOM: u64 = 0x100_0000;

    fn block(memory: &mut VirtualMemory, uc: &mut Engine<()>, arch: &Arch, size: u64) -> u64 {
        return memory.allocate(uc, arch, 0, size, 0, NEW, 4).unwrap().0;
    }

    /// The permissions the emulator has for the page at `address`.
    fn access(uc: &Engine<()>, address: u64) -> Permission {
        let regions = uc.mem_regions();
        let region = regions
            .iter()
            .find(|region| region.begin <= address && address <= region.end);
        return region.unwrap().permission;
    }

    #[test]
    fn a_block_that_no_computer_has_room_for_is_refused() {
        let mut uc = new_engine(&BIT64, ());
        let mut memory = VirtualMemory::default();
        for flags in [MEM_RESERVE, NEW] {
            let block = memory.allocate(&mut uc, &BIT64, 0, 1 << 45, 0, flags, 4);
            assert!(matches!(block, Err(MemoryError::Status(STATUS_NO_MEMORY))));
        }
        let block = memory.allocate(&mut uc, &BIT64, 0, 1 << 36, 0, MEM_RESERVE, 4);
        assert!(block.is_ok());
    }

    #[test]
    fn committing_again_changes_the_protection() {
        for arch in [&BIT64, &BIT32] {
            let mut uc = new_engine(arch, ());
            let mut memory = VirtualMemory::default();
            let (base, _) = memory
                .allocate(&mut uc, arch, 0, 0x4000, 0, NEW, 2)
                .unwrap();
            let part = base + 0x1010;
            let committed = memory.allocate(&mut uc, arch, part, 0x10, 0, MEM_COMMIT, 0x40);
            assert_eq!(committed.unwrap(), (base + 0x1000, 0x1000));
            for (offset, protection, allowed) in [
                (0, 0x02, Permission::READ),
                (0x1000, 0x40, Permission::ALL),
                (0x2000, 0x02, Permission::READ),
            ] {
                let page = base + offset;
                assert_eq!(memory.query(page).unwrap().protect, protection);
                assert_eq!(access(&uc, page), allowed);
            }
        }
    }

    #[test]
    fn pages_that_can_run_can_be_read() {
        let mut uc = new_engine(&BIT64, ());
        let mut memory = VirtualMemory::default();
        let readable = Permission::READ | Permission::EXEC;
        let (base, _) = memory
            .allocate(&mut uc, &BIT64, 0, 0x3000, 0, NEW, 0x10)
            .unwrap();
        assert_eq!(access(&uc, base), readable);
        memory.protect(&mut uc, base, 0x1000, 0x04).unwrap();
        memory.protect(&mut uc, base, 0x1000, 0x10).unwrap();
        assert_eq!(access(&uc, base), readable);
        assert_eq!(memory.query(base).unwrap().protect, 0x10);
        memory
            .allocate(&mut uc, &BIT64, base, 0x1000, 0, MEM_COMMIT, 0x10)
            .unwrap();
        assert_eq!(access(&uc, base), readable);
    }

    /// The answers are those of Windows 11 for the same requests.
    #[test]
    fn blocks_can_be_released_in_parts() {
        for arch in [&BIT64, &BIT32] {
            let mut uc = new_engine(arch, ());
            let mut memory = VirtualMemory::default();
            let free = |uc: &mut Engine<()>, memory: &mut VirtualMemory, request: (u64, u64)| {
                let (address, size) = request;
                return memory
                    .free(uc, address, size, MEM_RELEASE)
                    .map_err(MemoryError::status);
            };
            let whole = block(&mut memory, &mut uc, arch, 0x4000);
            let released = Ok((whole, 0x4000));
            assert_eq!(free(&mut uc, &mut memory, (whole, 0x4000)), released);
            assert_eq!(
                free(&mut uc, &mut memory, (whole, 0)),
                Err(STATUS_MEMORY_NOT_ALLOCATED)
            );

            let base = block(&mut memory, &mut uc, arch, 0x8000);
            uc.mem_write(base + 0x4000, b"kept").unwrap();
            assert_eq!(
                free(&mut uc, &mut memory, (base + 0x1000, 0)),
                Err(STATUS_FREE_VM_NOT_AT_BASE)
            );
            assert_eq!(
                free(&mut uc, &mut memory, (base + 0x4000, 0x5000)),
                Err(STATUS_UNABLE_TO_FREE_VM)
            );
            let middle = (base + 0x3010, 0x10);
            let released = Ok((base + 0x3000, 0x1000));
            assert_eq!(free(&mut uc, &mut memory, middle), released);
            assert!(memory.query(base + 0x3000).is_none());
            assert!(uc.mem_read_as_vec(base + 0x3000, 1).is_err());
            for (address, allocation, size) in [
                (base, base, 0x3000),
                (base + 0x4000, base + 0x4000, 0x4000),
            ] {
                let info = memory.query(address).unwrap();
                assert_eq!(info.allocation_base, allocation);
                assert_eq!(info.region_size, size);
            }
            assert_eq!(uc.mem_read_as_vec(base + 0x4000, 4).unwrap(), b"kept");
            for (start, size) in [(base + 0x4000, 0x4000), (base + 0x10, 0x3000)] {
                let start_page = start & !0xFFF;
                let released = Ok((start_page, size));
                assert_eq!(free(&mut uc, &mut memory, (start, 0)), released);
            }
            assert!(uc.mem_regions().is_empty());
        }
    }

    #[test]
    fn a_commit_does_not_split_its_pages() {
        let mut uc = new_engine(&BIT64, ());
        let mut memory = VirtualMemory::default();
        let (base, size) = memory
            .allocate(&mut uc, &BIT64, 0, 0x100_0000, 0, MEM_RESERVE, 4)
            .unwrap();
        memory
            .allocate(&mut uc, &BIT64, base, size / 2, 0, MEM_COMMIT, 4)
            .unwrap();
        assert_eq!(uc.mem_regions().len(), 2);
        assert_eq!(memory.query(base).unwrap().region_size, size / 2);
        assert_eq!(memory.query(base + size / 2).unwrap().state, MEM_RESERVE);
    }

    #[test]
    fn small_blocks_leave_room_behind_larger_ones() {
        for arch in [&BIT64, &BIT32] {
            let mut uc = new_engine(arch, ());
            let mut memory = VirtualMemory {
                room: ROOM,
                ..VirtualMemory::default()
            };
            let buffer = block(&mut memory, &mut uc, arch, 0x2_5000);
            let image = block(&mut memory, &mut uc, arch, 0x31_0000);
            assert_eq!(image, buffer + 0x3_0000);
            let first = block(&mut memory, &mut uc, arch, 0x1000);
            assert_eq!(first, image + 0x31_0000 + ROOM);
            assert_eq!(block(&mut memory, &mut uc, arch, 0x1000), first + 0x1_0000);
        }
    }

    #[test]
    fn blocks_are_packed_when_nobody_needs_the_room() {
        let mut uc = new_engine(&BIT32, ());
        let mut memory = VirtualMemory::default();
        let image = block(&mut memory, &mut uc, &BIT32, 0x31_0000);
        assert_eq!(
            block(&mut memory, &mut uc, &BIT32, 0x1000),
            image + 0x31_0000
        );
    }

    #[test]
    fn room_is_given_up_before_a_request_fails() {
        let mut uc = new_engine(&BIT32, ());
        let mut memory = VirtualMemory {
            room: ROOM,
            ..VirtualMemory::default()
        };
        let top = BIT32.user_top - REGION_ALIGNMENT;
        let most = block(&mut memory, &mut uc, &BIT32, top - 0x4_0000);
        let next = block(&mut memory, &mut uc, &BIT32, 0x1000);
        assert_eq!(next, most + top - 0x4_0000);
        let high = memory
            .allocate(&mut uc, &BIT32, 0, 0x1000, 0, NEW | MEM_TOP_DOWN, 4)
            .unwrap()
            .0;
        assert_eq!(high, BIT32.user_top - REGION_ALIGNMENT);
    }
}
