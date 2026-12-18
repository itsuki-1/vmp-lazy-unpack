pub mod trap_flag;

use crate::windows::memory::VirtualMemory;

#[derive(Default)]
pub struct State {
    pub trap_flag: trap_flag::TrapFlag,
    pub virtual_memory: VirtualMemory,
}
