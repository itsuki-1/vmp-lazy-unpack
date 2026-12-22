use x86rc_emu::Engine;

use crate::arch::{BIT32, BIT64};
use crate::catalog::Catalog;
use crate::error::Result;
use crate::guest::write_u32;
use crate::windows::bit32::wow64::{prepare_user_mode, Bit32Modules};
use crate::windows::process::{setup_process, ProcessLayout};
use crate::windows::{new_engine, Environment, SetupInput};

static LAYOUT: ProcessLayout = ProcessLayout {
    teb_size: 0x1000,
    loader_length: 0x30,
    peb_processors: 0x64,
    heap_flags: 0x40,
    peb_version: 0xA4,
    parameters_size: 0x2D0,
    environment_size: 0x290,
};

pub fn create_engine<D>(catalog: &Catalog, data: D) -> Result<Engine<D>> {
    return Ok(new_engine(
        if catalog.wow64()? { &BIT64 } else { &BIT32 },
        data,
    ));
}

pub fn setup<D>(
    uc: &mut Engine<D>,
    input: &SetupInput,
    argument_count: &dyn Fn(&str) -> Option<u32>,
) -> Result<Environment> {
    let wow64 = input.catalog.wow64()?;
    let modules = Bit32Modules {
        wow64,
        argument_count,
    };
    return setup_process(
        uc,
        input,
        &modules,
        &LAYOUT,
        wow64,
        |uc, stack_pointer| prepare_user_mode(uc, stack_pointer, wow64),
        |uc, stack_pointer, image_start| {
            let arguments = [BIT32.return_sentinel, image_start, 1, 0];
            for (index, value) in arguments.into_iter().enumerate() {
                write_u32(uc, stack_pointer + 4 * index as u64, value)?;
            }
            return Ok(());
        },
    );
}
