pub mod memory;
pub mod section;
pub mod system;
pub mod thread;

use crate::api::{common, entry, Handler};

/// What differs in a 32-bit process: its blocks are regions of their own, and
/// none come from the synthetic heap.
pub fn handler(symbol: &str) -> Option<Handler> {
    return match symbol {
        "ntallocatevirtualmemory" => entry(memory::nt_allocate_virtual_memory, 6),
        "ntfreevirtualmemory" => entry(memory::nt_free_virtual_memory, 4),
        "virtualalloc" => entry(memory::virtual_alloc, 4),
        "virtualfree" => entry(memory::virtual_free, 3),
        _ => common::handler(symbol),
    };
}
