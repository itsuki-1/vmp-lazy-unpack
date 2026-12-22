use object::pe::IMAGE_DIRECTORY_ENTRY_RESOURCE;
use serde_json::json;

use crate::api::common::set_error;
use crate::api::startup::{guest_text, LOCALE};
use crate::api::{entry, Arguments, Call, Handler, Reply};
use crate::error::Result;
use crate::guest::{decode_utf16, read_ptr, read_u32, read_uint};
use crate::pe::Pe;
use crate::report::to_object;
use crate::tracer::Engine;
use crate::windows::constants::{
    ERROR_RESOURCE_DATA_NOT_FOUND, ERROR_RESOURCE_LANG_NOT_FOUND, ERROR_RESOURCE_NAME_NOT_FOUND,
};
use crate::windows::PAGE_SIZE;

const DIRECTORY_SIZE: u64 = 16;
const ENTRY_SIZE: u64 = 8;
const SUBDIRECTORY: u64 = 0x8000_0000;
const NAMED: u64 = 0x8000_0000;

/// A type or a name of a resource, which is a number or a text.
#[derive(Clone, Debug, PartialEq)]
enum Key {
    Number(u64),
    Text(String),
}

impl Key {
    fn read(uc: &Engine, value: u64, wide: bool) -> Result<Key> {
        if value <= 0xFFFF {
            return Ok(Key::Number(value));
        }
        let text = guest_text(uc, value, wide)?.to_uppercase();
        let number = text
            .strip_prefix('#')
            .and_then(|digits| digits.parse().ok());
        return Ok(number.map_or(Key::Text(text), Key::Number));
    }
}

/// The resources of a module in guest memory.
struct Resources {
    module: u64,
    root: u64,
}

impl Resources {
    /// A null module is the program itself.
    fn of(uc: &Engine, call: &Call, module: u64) -> Result<Option<Resources>> {
        let module = if module == 0 {
            read_ptr(uc, call.arch, call.arch.peb_base + 2 * call.arch.ptr)?
        } else {
            module & !0xFFFF
        };
        let headers = uc.mem_read_as_vec(module, PAGE_SIZE as usize)?;
        let Ok(pe) = Pe::load(headers) else {
            return Ok(None);
        };
        let directory = pe.directory(IMAGE_DIRECTORY_ENTRY_RESOURCE)?;
        let root = module + u64::from(directory.virtual_address);
        return Ok((directory.size != 0).then_some(Resources { module, root }));
    }

    fn entry_key(&self, uc: &Engine, name: u64) -> Result<Key> {
        if name & NAMED == 0 {
            return Ok(Key::Number(name));
        }
        let address = self.root + (name & !NAMED);
        let length = read_uint(uc, address, 2)?;
        let bytes = uc.mem_read_as_vec(address + 2, 2 * length as usize)?;
        return Ok(Key::Text(decode_utf16(&bytes).to_uppercase()));
    }

    /// Goes one level down, to `key` or without one to the first entry.
    fn descend(&self, uc: &Engine, directory: u64, key: Option<&Key>) -> Result<Option<u64>> {
        let count = read_uint(uc, directory + 12, 2)? + read_uint(uc, directory + 14, 2)?;
        for index in 0..count {
            let entry = directory + DIRECTORY_SIZE + index * ENTRY_SIZE;
            let found = match key {
                Some(key) => self.entry_key(uc, read_u32(uc, entry)?)? == *key,
                None => true,
            };
            if found {
                return read_u32(uc, entry + 4).map(Some).map_err(Into::into);
            }
        }
        return Ok(None);
    }

    /// Address of the data entry, which is what `HRSRC` stands for, or the
    /// error for what is missing.
    fn find(
        &self,
        uc: &Engine,
        [kind, name]: [Key; 2],
        language: u64,
    ) -> Result<std::result::Result<u64, u64>> {
        let mut offset = SUBDIRECTORY;
        for (keys, missing) in [
            (vec![Some(kind)], ERROR_RESOURCE_NAME_NOT_FOUND),
            (vec![Some(name)], ERROR_RESOURCE_NAME_NOT_FOUND),
            (languages(language), ERROR_RESOURCE_LANG_NOT_FOUND),
        ] {
            if offset & SUBDIRECTORY == 0 {
                return Ok(Err(missing));
            }
            let directory = self.root + (offset & !SUBDIRECTORY);
            let mut next = None;
            for key in keys {
                if next.is_none() {
                    next = self.descend(uc, directory, key.as_ref())?;
                }
            }
            let Some(next) = next else {
                return Ok(Err(missing));
            };
            offset = next;
        }
        if offset & SUBDIRECTORY != 0 {
            return Ok(Err(ERROR_RESOURCE_LANG_NOT_FOUND));
        }
        return Ok(Ok(self.root + offset));
    }
}

/// The languages Windows looks for when it is asked for one. `None` stands for
/// the first there is.
fn languages(asked: u64) -> Vec<Option<Key>> {
    const PRIMARY: u64 = 0x3FF;
    let number = |language| Some(Key::Number(language));
    let user = [number(LOCALE), number(LOCALE & PRIMARY)];
    if asked == 0 {
        return [&[number(0)][..], &user, &[None]].concat();
    }
    if asked & PRIMARY == 0 {
        return [&user[..], &[number(0), None]].concat();
    }
    return vec![number(asked), number(asked & PRIMARY), number(0)];
}

fn find_resource(
    uc: &mut Engine,
    call: &Call,
    module: u64,
    [kind, name, language]: [u64; 3],
    wide: bool,
) -> Result<Reply> {
    let (kind, name) = (Key::read(uc, kind, wide)?, Key::read(uc, name, wide)?);
    let details = json!({ "type": format!("{:?}", kind), "name": format!("{:?}", name) });
    let Some(resources) = Resources::of(uc, call, module)? else {
        return set_error(uc, ERROR_RESOURCE_DATA_NOT_FOUND, 0);
    };
    let found = resources.find(uc, [kind, name], language & 0xFFFF)?;
    if let Err(error) = found {
        uc.data_mut().process.last_error = error;
    }
    return Reply::value(found.unwrap_or(0), to_object(details));
}

fn load_resource(uc: &mut Engine, call: &Call, args: Arguments) -> Result<Reply> {
    let [module, entry, ..] = *args;
    let resources = Resources::of(uc, call, module)?;
    let Some(resources) = resources.filter(|_| entry != 0) else {
        return Reply::status(0);
    };
    return Reply::status(resources.module + read_u32(uc, entry)?);
}

fn size_of_resource(uc: &mut Engine, _call: &Call, args: Arguments) -> Result<Reply> {
    if args[1] == 0 {
        return Reply::status(0);
    }
    return Reply::status(read_u32(uc, args[1] + 4)?);
}

/// Resources, the usual hiding place of a payload.
pub fn handler(symbol: &str) -> Option<Handler> {
    return match symbol {
        "findresourcea" => entry(
            |uc, call, args| find_resource(uc, call, args[0], [args[2], args[1], 0], false),
            3,
        ),
        "findresourcew" => entry(
            |uc, call, args| find_resource(uc, call, args[0], [args[2], args[1], 0], true),
            3,
        ),
        // The type comes first here.
        "findresourceexa" => entry(
            |uc, call, args| find_resource(uc, call, args[0], [args[1], args[2], args[3]], false),
            4,
        ),
        "findresourceexw" => entry(
            |uc, call, args| find_resource(uc, call, args[0], [args[1], args[2], args[3]], true),
            4,
        ),
        "loadresource" => entry(load_resource, 2),
        "lockresource" => entry(|_, _, args| Reply::status(args[0]), 1),
        "sizeofresource" => entry(size_of_resource, 2),
        "freeresource" => entry(|_, _, _| Reply::status(0), 1),
        _ => None,
    };
}

#[cfg(test)]
mod tests {
    use object::LittleEndian as LE;
    use x86rc_emu::Permission;

    use super::*;
    use crate::arch::{Arch, BIT32, BIT64};
    use crate::guest::{utf16_bytes, write_ptr};
    use crate::pe::headers_mut;
    use crate::testing::{call, engine, image, place};

    const MODULE: u64 = 0x40_0000;
    const RESOURCES: u32 = 0x1000;

    /// Text of a resource name as the directory stores it.
    fn stored_name(text: &str) -> Vec<u8> {
        let mut data = (text.len() as u16).to_le_bytes().to_vec();
        data.extend(utf16_bytes(text));
        return data;
    }

    /// Type 10 with the names 101 and PAYLOAD, one language each.
    fn directory() -> Vec<u8> {
        let mut data = vec![0u8; 0x100];
        let mut put = |offset: usize, values: &[u32]| {
            for (index, value) in values.iter().enumerate() {
                let at = offset + 4 * index;
                data[at..at + 4].copy_from_slice(&value.to_le_bytes());
            }
        };
        put(0x00, &[0, 0, 0, 1 << 16, 10, 0x8000_0018]);
        put(
            0x18,
            &[
                0,
                0,
                0,
                1 << 16 | 1,
                0x8000_00A0,
                0x8000_0038,
                101,
                0x8000_0050,
            ],
        );
        put(0x38, &[0, 0, 0, 1 << 16, 0x409, 0x70]);
        put(0x50, &[0, 0, 0, 1 << 16, 0x409, 0x80]);
        put(0x70, &[RESOURCES + 0xC0, 7, 0, 0]);
        put(0x80, &[RESOURCES + 0xD0, 5, 0, 0]);
        let name = stored_name("PAYLOAD");
        data[0xA0..0xA0 + name.len()].copy_from_slice(&name);
        data[0xC0..0xC7].copy_from_slice(b"by name");
        data[0xD0..0xD5].copy_from_slice(b"by id");
        return data;
    }

    fn process(arch: &'static Arch) -> Engine {
        let mut uc = engine(arch);
        let mut pe = image(arch, MODULE, 0x1000, &[(b".rsrc", &directory())]);
        let headers = headers_mut(pe.data_mut()).unwrap();
        let entry = &mut headers.directories[IMAGE_DIRECTORY_ENTRY_RESOURCE];
        entry.virtual_address.set(LE, RESOURCES);
        entry.size.set(LE, 0x100);
        let mapped = Pe::parse(pe.take_data()).unwrap().memory_image().unwrap();
        uc.mem_map(MODULE, mapped.len() as u64, Permission::ALL)
            .unwrap();
        uc.mem_write(MODULE, &mapped).unwrap();
        uc.mem_map(arch.peb_base, 0x1000, Permission::ALL).unwrap();
        write_ptr(&mut uc, arch, arch.peb_base + 2 * arch.ptr, MODULE).unwrap();
        return uc;
    }

    fn content(uc: &mut Engine, module: u64, found: u64) -> Vec<u8> {
        let size = call(uc, "sizeofresource", &[module, found]).unwrap();
        let loaded = call(uc, "loadresource", &[module, found]).unwrap();
        let data = call(uc, "lockresource", &[loaded]).unwrap();
        return uc.mem_read_as_vec(data, size as usize).unwrap();
    }

    #[test]
    fn resources_are_found_by_number_and_name() {
        for arch in [&BIT64, &BIT32] {
            let mut uc = process(arch);
            for module in [0, MODULE] {
                let found = call(&mut uc, "findresourcew", &[module, 101, 10]).unwrap();
                assert_eq!(content(&mut uc, module, found), b"by id");
                let mut name = utf16_bytes("payload");
                name.extend([0, 0]);
                let (name, kind) = (place(&mut uc, &name), place(&mut uc, b"#10\0"));
                let found = call(&mut uc, "findresourcew", &[module, name, 10]).unwrap();
                assert_eq!(content(&mut uc, module, found), b"by name");
                let found = call(&mut uc, "findresourceexa", &[module, kind, 101, 0]).unwrap();
                assert_eq!(content(&mut uc, module, found), b"by id");
            }
        }
    }

    /// Resource 1 of type 10 in some languages. The data is the language.
    fn translated(arch: &'static Arch, languages: &[u32]) -> Engine {
        let mut uc = process(arch);
        let root = MODULE + u64::from(RESOURCES);
        let mut words = vec![0, 0, 0, 1 << 16, 10, 0x8000_0018];
        words.extend([0, 0, 0, 1 << 16, 1, 0x8000_0030]);
        words.extend([0, 0, 0, (languages.len() as u32) << 16]);
        let entries = 0x40 + 8 * languages.len() as u32;
        for (index, language) in (0u32..).zip(languages) {
            words.extend([*language, entries + 16 * index]);
        }
        for language in languages {
            words.extend([*language, 4, 0, 0]);
        }
        let data: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        uc.mem_write(root, &data).unwrap();
        return uc;
    }

    /// The answers are those of Windows 11 set to American English.
    #[test]
    fn a_resource_is_found_in_the_language_of_windows() {
        const MISSING: u64 = 1815;
        for arch in [&BIT64, &BIT32] {
            for (languages, asked, found) in [
                (&[0x407, 0x409][..], 0, Ok(0x409)),
                (&[0x407, 0x409], 0x407, Ok(0x407)),
                (&[0x407, 0x409], 0x809, Err(MISSING)),
                (&[0, 0x407, 0x409], 0, Ok(0)),
                (&[0, 0x407, 0x409], 0x400, Ok(0x409)),
                (&[0, 0x407], 0x800, Ok(0)),
                (&[0, 0x407], 0x40C, Ok(0)),
                (&[7, 0x407], 0, Ok(7)),
                (&[7, 0x407], 0x807, Ok(7)),
                (&[9, 0x807], 0, Ok(9)),
                (&[9, 0x807], 0x407, Err(MISSING)),
            ] {
                let mut uc = translated(arch, languages);
                let entry = call(&mut uc, "findresourceexw", &[0, 10, 1, asked]).unwrap();
                let answer = if entry == 0 {
                    Err(uc.data().process.last_error)
                } else {
                    Ok(read_u32(&uc, entry).unwrap())
                };
                assert_eq!(answer, found, "{:x?} {:x}", languages, asked);
                if asked == 0 {
                    let plain = call(&mut uc, "findresourcew", &[0, 1, 10]);
                    assert_eq!(plain, Some(entry));
                }
            }
        }
    }

    #[test]
    fn missing_resources_are_reported() {
        let mut uc = process(&BIT64);
        assert_eq!(call(&mut uc, "findresourcew", &[0, 102, 10]), Some(0));
        assert_eq!(uc.data().process.last_error, ERROR_RESOURCE_NAME_NOT_FOUND);
        assert_eq!(call(&mut uc, "findresourcew", &[0, 101, 24]), Some(0));
        assert_eq!(call(&mut uc, "loadresource", &[0, 0]), Some(0));
        assert_eq!(call(&mut uc, "sizeofresource", &[0, 0]), Some(0));
    }
}
