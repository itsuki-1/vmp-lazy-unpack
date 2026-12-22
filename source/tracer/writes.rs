use crate::imports::bit64::arx::capture_snapshot;
use crate::tracer::{Engine, Tracer};
use crate::windows::PAGE_SIZE;

fn mark_written(tracer: &mut Tracer, address: u64, size: u64) {
    let end = address.saturating_add(size);
    for (start, range_end, _) in &tracer.discovery.packed_ranges {
        let (left, right) = (address.max(*start), end.min(*range_end));
        if left < right {
            for page in left / PAGE_SIZE..=(right - 1) / PAGE_SIZE {
                tracer.unpack.written_pages.insert(page);
            }
        }
    }
}

pub fn on_write(uc: &mut Engine, address: u64, size: usize, value: i64) {
    let value = value as u64;
    let truncated = if size == 4 {
        value & 0xFFFF_FFFF
    } else {
        value
    };
    let tracer = uc.data_mut();
    let imports = &tracer.imports;
    let interesting = ((size == 4 || size == 8) && imports.targets.contains_key(&truncated))
        || imports
            .arx
            .as_ref()
            .is_some_and(|arx| arx.in_range(size, value));
    if !interesting {
        return;
    }
    record_import_write(tracer, address, size as u64, value);
    observe_arx(uc, address, size, value);
}

pub fn record_image_write(uc: &mut Engine, address: u64, size: u64, value: u64) {
    let tracer = uc.data_mut();
    mark_written(tracer, address, size);
    record_import_write(tracer, address, size, value);
}

/// Reports a store the host made for the guest, which the write hooks and the
/// emulator's dirty pages miss. A wide one can hold several import pointers.
pub fn record_host_write(uc: &mut Engine, address: u64, data: &[u8]) {
    let tracer = uc.data_mut();
    if !tracer.in_module(address) {
        return;
    }
    mark_written(tracer, address, data.len() as u64);
    let width = tracer.arch.ptr_len();
    for (index, chunk) in data.chunks_exact(width).enumerate() {
        let mut value = [0u8; 8];
        value[..width].copy_from_slice(chunk);
        let slot = address + (index * width) as u64;
        on_write(uc, slot, width, i64::from_le_bytes(value));
    }
}

fn record_import_write(tracer: &mut Tracer, address: u64, size: u64, value: u64) {
    if size != tracer.arch.ptr {
        return;
    }
    let target = value & tracer.arch.mask;
    if tracer.imports.targets.contains_key(&target) {
        tracer.unpack.resolved_import_writes.insert(address, target);
    }
}

fn observe_arx(uc: &mut Engine, address: u64, size: usize, value: u64) {
    let tracer = uc.data();
    let Some(arx) = &tracer.imports.arx else {
        return;
    };
    if !arx.accepts(address, size, value, &tracer.imports.targets) {
        return;
    }
    let snapshot = match capture_snapshot(uc) {
        Ok(Some(snapshot)) => snapshot,
        Ok(None) => return,
        Err(failure) => {
            uc.data_mut().fail(failure);
            return;
        }
    };
    if let Some(arx) = &mut uc.data_mut().imports.arx {
        arx.observe(address, value, snapshot.0, snapshot.1);
    }
}
