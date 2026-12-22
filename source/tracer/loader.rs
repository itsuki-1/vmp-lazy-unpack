use crate::api::common::heap_block;
use crate::error::Result;
use crate::pe::Pe;
use crate::tracer::{mapped_end, Engine, Tracer};
use crate::windows::{round_down, round_up, PAGE_SIZE};

/// Base, size and entry point of the image around `address`, when it lies in
/// memory the guest allocated and mapped the image into itself.
fn image_around(uc: &Engine, address: u64) -> Option<(u64, u64, u64)> {
    let tracer = uc.data();
    let (base, size) = tracer.allocation_at(address)?;
    let headers = uc
        .mem_read_as_vec(base, size.min(PAGE_SIZE) as usize)
        .ok()
        .and_then(|headers| Pe::load(headers).ok())?;
    let (arch, header) = (tracer.arch, headers.optional_header);
    let fits = headers.image_size() <= size;
    let native = headers.machine == arch.machine && header.magic == arch.magic;
    let entry = base + u64::from(header.address_of_entry_point);
    return (fits && native).then_some((base, headers.image_size(), entry));
}

/// Base and size of the image whose entry point is at `address`.
fn entered_image(uc: &Engine, address: u64) -> Option<(u64, u64)> {
    let (base, size, entry) = image_around(uc, address)?;
    return (entry == address).then_some((base, size));
}

/// Returns the image entered at `address`, as a loader does after decrypting
/// and mapping its payload.
pub fn mapped_image(uc: &Engine, address: u64) -> Result<Option<Pe>> {
    let Some((base, size)) = entered_image(uc, address) else {
        return Ok(None);
    };
    let image = uc.mem_read_as_vec(base, size as usize)?;
    return Pe::from_memory_image(image, base).map(Some);
}

pub fn is_followed(tracer: &Tracer, address: u64) -> bool {
    let ranges = &tracer.unpack.followed;
    return ranges
        .iter()
        .any(|(start, end)| *start <= address && address < *end);
}

/// Forgets followed memory that a call has released. The next block can get
/// the same address, and entering an image in it has to be noticed.
pub fn forget_released(uc: &mut Engine) {
    if uc.data().unpack.followed.is_empty() {
        return;
    }
    let mut followed = std::mem::take(&mut uc.data_mut().unpack.followed);
    followed.retain(|&(start, end)| mapped_end(uc, start) >= end);
    uc.data_mut().unpack.followed = followed;
}

/// Whether to run code outside the image: what a loader puts into memory of
/// its own, like shellcode that maps the payload, and the loader itself when
/// the payload calls back into it. Entering an image is left to the caller,
/// also when some of its code ran before, like a callback of the payload.
pub fn follow(uc: &mut Engine, address: u64) -> bool {
    let entries = &mut uc.data_mut().unpack.image_entries;
    if let Some(index) = entries.iter().position(|entry| *entry == address) {
        entries.remove(index);
        if entered_image(uc, address).is_some() {
            return false;
        }
    }
    let tracer = uc.data();
    if is_followed(tracer, address) {
        return true;
    }
    let discovery = &tracer.discovery;
    // Restored code is waited for in an image that unpacks itself.
    if !discovery.packed_ranges.is_empty() || !discovery.loader_exit_ranges.is_empty() {
        return false;
    }
    let block = tracer
        .allocation_at(address)
        .or_else(|| heap_block(uc, address));
    let Some((base, size)) = block else {
        return false;
    };
    let entry = image_around(uc, address).map(|(_, _, entry)| entry);
    if entry == Some(address) {
        return false;
    }
    // Blocks of the heap share pages, and only a whole page can be executable.
    let pages = (
        round_down(base, PAGE_SIZE),
        round_up(base + size, PAGE_SIZE),
    );
    let unpack = &mut uc.data_mut().unpack;
    unpack.image_entries.extend(entry);
    unpack.followed.push(pages);
    return true;
}

#[cfg(test)]
mod tests {
    use crate::arch::{BIT32, BIT64};
    use crate::report::EventKind;
    use crate::testing::place;
    use crate::tracer::testing::{process, run, IMAGE, LEAVE, MODES, OUTSIDE};
    use crate::windows::{round_down, PAGE_SIZE};

    #[test]
    fn code_in_a_block_of_the_heap_is_followed() {
        for arch in [&BIT64, &BIT32] {
            for mode in MODES {
                let mut uc = process(arch, &[]);
                place(&mut uc, b"something before it");
                let block = place(&mut uc, &LEAVE);
                // mov rax, block; jmp rax
                let prefix: &[u8] = if arch.bits == 64 { &[0x48] } else { &[] };
                let mut code = [prefix, &[0xB8]].concat();
                code.extend(&block.to_le_bytes()[..arch.ptr_len()]);
                code.extend([0xFF, 0xE0]);
                uc.mem_write(IMAGE, &code).unwrap();
                assert_eq!(run(&mut uc, mode), (EventKind::ModuleExit, OUTSIDE));
                let page = round_down(block, PAGE_SIZE);
                let followed = &uc.data().unpack.followed;
                assert_eq!(followed[..], [(page, page + PAGE_SIZE)]);
            }
        }
    }
}
