//! Resources that the protector keeps encrypted.
//!
//! It takes most resources out of the file and stores them with a directory of
//! its own, in which its runtime looks when the program asks for one. This has
//! the three levels of the directory Windows knows, for type, name and
//! language, but each table starts with nothing but two counts. One key
//! encrypts the numbers and texts in it as well as the data.

use std::cell::Cell;
use std::collections::BTreeMap;
use std::ops::Range;

use object::pe::{
    IMAGE_DIRECTORY_ENTRY_RESOURCE, IMAGE_RESOURCE_DATA_IS_DIRECTORY as IS_DIRECTORY,
    IMAGE_RESOURCE_NAME_IS_STRING as IS_TEXT, IMAGE_SCN_CNT_INITIALIZED_DATA, IMAGE_SCN_MEM_READ,
};
use object::read::pe::{
    ResourceDirectory, ResourceDirectoryEntryData, ResourceDirectoryTable, ResourceNameOrId,
};
use object::LittleEndian as LE;

use crate::binary::{clamped_slice, read_u32, write_u32};
use crate::error::{error, Result};
use crate::imports::xor::keystream;
use crate::pe::{headers_mut, word, Pe, Section};

const SECTION_NAME: [u8; 8] = *b".rsrc\0\0\0";
/// What a program can load, which bounds the size of the output too.
const IMAGE_LIMIT: u64 = 1 << 31;
/// More than this is no directory but a coincidence or an attempt to keep this
/// tool busy. Tables can lead back to each other.
const RESOURCE_LIMIT: usize = 0x1_0000;
const ENTRY_LIMIT: usize = 4 * RESOURCE_LIMIT;
/// So many characters of a name count like another entry.
const LONG_TEXT: usize = 64;
const TEXT_LIMIT: usize = 0x1000;
/// Types with a text instead of a number that are tried to find the key.
const TEXT_TYPE_LIMIT: u32 = 0x100;
/// How much the search reads at most for each byte of a large image. Ordinary
/// code needs less than one of these.
const READS_PER_BYTE: usize = 4;
const LARGE_IMAGE: usize = 0x100_0000;
/// The keystream of the data repeats after this many bytes.
const KEYSTREAM_PERIOD: usize = 0x100;
const SCAN_BLOCK: usize = 0x1000;
const DATA_ALIGNMENT: usize = 16;

/// A type, a name or a language. In a directory texts come before numbers and
/// both are sorted.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Id {
    Text(Vec<u16>),
    Number(u16),
}

type Level<T> = BTreeMap<Id, T>;
type Tree = Level<Level<Level<Resource>>>;

#[derive(Clone, Debug, PartialEq)]
struct Resource {
    code_page: u32,
    data: Vec<u8>,
}

/// An encrypted resource and where its data is in the image.
struct Hidden {
    path: [Id; 3],
    data: Range<usize>,
    code_page: u32,
}

impl Id {
    fn size(&self) -> usize {
        return match self {
            Id::Text(text) => 2 * text.len(),
            Id::Number(_) => 0,
        };
    }
}

fn insert(tree: &mut Tree, [kind, name, language]: [Id; 3], resource: Resource) {
    let names = tree.entry(kind).or_default();
    names.entry(name).or_default().insert(language, resource);
}

/// The directory of the protector, if there is one at `root` and `key` is
/// right. Offsets in it count from the root.
struct HiddenDirectory<'a> {
    image: &'a [u8],
    root: usize,
    key: u32,
    /// How many numbers and characters may still be read.
    left: &'a Cell<usize>,
}

impl HiddenDirectory<'_> {
    fn count_read(&self) -> Option<()> {
        self.left.set(self.left.get().checked_sub(1)?);
        return Some(());
    }

    fn word(&self, offset: u32) -> Option<u32> {
        self.count_read()?;
        let value = read_u32(self.image, self.root.checked_add(offset as usize)?).ok()?;
        return Some(value ^ self.key);
    }

    fn text(&self, offset: u32) -> Option<Vec<u16>> {
        let encrypted = self.image.get(self.root.checked_add(offset as usize)?..)?;
        let mut text = Vec::new();
        for (index, unit) in encrypted.chunks_exact(2).take(TEXT_LIMIT).enumerate() {
            self.count_read()?;
            let unit = u16::from_le_bytes([unit[0], unit[1]]) ^ keystream(self.key, index) as u16;
            if unit == 0 {
                return (!text.is_empty()).then_some(text);
            }
            text.push(unit);
        }
        return None;
    }

    /// The entries of a table, each with the place it leads to, which has this
    /// mark. Code is given up after a few numbers, so texts come last.
    fn entries(&self, table: u32, mark: u32) -> Option<Vec<(Id, u32)>> {
        let texts = u16::try_from(self.word(table)?).ok()?;
        let numbers = u16::try_from(self.word(table.checked_add(4)?)?).ok()?;
        let count = u32::from(texts) + u32::from(numbers);
        if count == 0 {
            return None;
        }
        let entries: Option<Vec<(u32, u32)>> = (0..count)
            .map(|index| {
                let entry = table.checked_add(8 + 8 * index)?;
                let (name, target) = (self.word(entry)?, self.word(entry.checked_add(4)?)?);
                let name = if index < u32::from(texts) {
                    name.checked_sub(IS_TEXT)?
                } else {
                    u16::try_from(name).ok()?.into()
                };
                return Some((name, target.checked_sub(mark)?));
            })
            .collect();
        return (0..)
            .zip(entries?)
            .map(|(index, (name, target)): (u32, _)| {
                let id = if index < u32::from(texts) {
                    Id::Text(self.text(name)?)
                } else {
                    Id::Number(name as u16)
                };
                return Some((id, target));
            })
            .collect();
    }

    fn resource(&self, path: [Id; 3], entry: u32) -> Option<Hidden> {
        let mut fields = [0u32; 4];
        for (index, field) in (0..).zip(&mut fields) {
            *field = self.word(entry.checked_add(4 * index)?)?;
        }
        let [address, size, code_page, reserved] = fields;
        let data = address as usize..(address as usize).checked_add(size as usize)?;
        return (reserved == 0 && data.end <= self.image.len()).then_some(Hidden {
            path,
            data,
            code_page,
        });
    }

    /// All resources. Nothing if any part of the directory makes no sense.
    fn resources(&self) -> Option<Vec<Hidden>> {
        let mut resources: Vec<Hidden> = Vec::new();
        let mut size = 0;
        for (kind, names) in self.entries(0, IS_DIRECTORY)? {
            for (name, languages) in self.entries(names, IS_DIRECTORY)? {
                for (language, entry) in self.entries(languages, 0)? {
                    let path = [kind.clone(), name.clone(), language];
                    let resource = self.resource(path, entry)?;
                    size += resource.data.len();
                    size += resource.path.iter().map(Id::size).sum::<usize>();
                    resources.push(resource);
                    if resources.len() > RESOURCE_LIMIT || size > self.image.len() {
                        return None;
                    }
                }
            }
        }
        return Some(resources);
    }
}

/// Places where the encrypted directory can start. Its counts are small, so
/// they have the upper bytes of the key. The first entry shows them as well,
/// with a mark on what it leads to and maybe one on its name.
fn possible_roots(image: &[u8]) -> Vec<usize> {
    // Two bytes to compare, the bits that count, and those that differ.
    const TESTS: [(usize, usize, u8, u8); 4] = [
        (2, 6, 0xFF, 0),
        (3, 7, 0xFF, 0),
        (3, 11, 0x7F, 0),
        (3, 15, 0xFF, 0x80),
    ];
    let mut roots = Vec::new();
    let end = image.len().saturating_sub(16);
    for start in (0..end).step_by(SCAN_BLOCK) {
        let length = SCAN_BLOCK.min(end - start);
        let mut mismatches = [0u8; SCAN_BLOCK];
        for (first, second, mask, difference) in TESTS {
            let pairs = image[start + first..][..length]
                .iter()
                .zip(&image[start + second..][..length]);
            for (mismatch, (first, second)) in mismatches.iter_mut().zip(pairs) {
                *mismatch |= ((first ^ second) & mask) ^ difference;
            }
        }
        roots.extend(memchr::memchr_iter(0, &mismatches[..length]).map(|offset| start + offset));
    }
    return roots;
}

/// Finds the encrypted resources and their key. The protector keeps them in
/// one of its sections, which hold code. Another section with such a directory
/// contains a protected file as data.
fn find_hidden(pe: &Pe, image: &[u8]) -> Option<(u32, Vec<Hidden>)> {
    let left = Cell::new(READS_PER_BYTE * image.len().max(LARGE_IMAGE));
    return possible_roots(image)
        .into_iter()
        .filter(|&root| {
            pe.section_by_rva(root as u64)
                .is_some_and(Section::is_executable)
        })
        .find_map(|root| {
            // The first number counts the types with a text, mostly none. If
            // there are any, the first entry is one.
            let first = read_u32(image, root).ok()?;
            let name = read_u32(image, root + 8).ok()?;
            let texts = if (first ^ name) & IS_TEXT == 0 {
                0..1
            } else {
                1..TEXT_TYPE_LIMIT
            };
            return texts
                .map(|texts| first ^ texts)
                .filter(|&key| key != 0)
                .find_map(|key| {
                    let directory = HiddenDirectory {
                        image,
                        root,
                        key,
                        left: &left,
                    };
                    return Some((key, directory.resources()?));
                });
        });
}

fn decrypt(data: &[u8], key: u32) -> Vec<u8> {
    let stream: [u8; KEYSTREAM_PERIOD] = std::array::from_fn(|index| keystream(key, index) as u8);
    let mut plain = data.to_vec();
    for chunk in plain.chunks_mut(KEYSTREAM_PERIOD) {
        for (byte, key) in chunk.iter_mut().zip(&stream) {
            *byte ^= key;
        }
    }
    return plain;
}

/// The readable entries of a table that Windows knows. No more than `left` are
/// looked at, which is counted down. Entries can share a long name.
fn children<'data>(
    section: ResourceDirectory<'data>,
    table: Option<ResourceDirectoryTable<'data>>,
    left: &mut usize,
) -> Vec<(Id, ResourceDirectoryEntryData<'data>)> {
    let entries = table.map_or(&[][..], |table| table.entries);
    let entries = &entries[..entries.len().min(*left)];
    *left -= entries.len();
    return entries
        .iter()
        .filter_map(|entry| {
            let id = match entry.name_or_id() {
                ResourceNameOrId::Id(number) => Id::Number(number),
                ResourceNameOrId::Name(name) => {
                    let units = name.data(section).ok()?;
                    *left = left.checked_sub(units.len() / LONG_TEXT)?;
                    Id::Text(units.iter().map(|unit| unit.get(LE)).collect())
                }
            };
            return Some((id, entry.data(section).ok()?));
        })
        .collect();
}

/// The resources the file has in the open: what the protector leaves for
/// Windows, like icons and the manifest.
fn open_resources(pe: &Pe, image: &[u8]) -> Tree {
    let mut tree = Tree::new();
    let directory = pe.directory(IMAGE_DIRECTORY_ENTRY_RESOURCE);
    let Some(directory) = directory.ok().filter(|found| found.virtual_address != 0) else {
        return tree;
    };
    let address = u64::from(directory.virtual_address);
    let section = ResourceDirectory::new(clamped_slice(image, address, image.len() as u64));
    let mut left = ENTRY_LIMIT;
    let mut size = 0;
    for (kind, names) in children(section, section.root().ok(), &mut left) {
        for (name, languages) in children(section, names.table(), &mut left) {
            for (language, entry) in children(section, languages.table(), &mut left) {
                let Some(entry) = entry.data() else {
                    continue;
                };
                let start = entry.offset_to_data.get(LE) as usize;
                let data = image.get(start..start.saturating_add(entry.size.get(LE) as usize));
                let Some(data) = data else {
                    continue;
                };
                size += data.len() + kind.size() + name.size() + language.size();
                if size > image.len() {
                    return tree;
                }
                let resource = Resource {
                    code_page: entry.code_page.get(LE),
                    data: data.to_vec(),
                };
                insert(&mut tree, [kind.clone(), name.clone(), language], resource);
            }
        }
    }
    return tree;
}

/// Builds the content of a resource section.
#[derive(Default)]
struct Writer<'a> {
    content: Vec<u8>,
    /// Names that are still to be written, with the place that refers to them.
    texts: Vec<(usize, &'a [u16])>,
}

impl<'a> Writer<'a> {
    /// Adds the table of a level and returns where its entries start.
    fn table<T>(&mut self, level: &'a Level<T>) -> Result<usize> {
        let count = |texts: bool| {
            let ids = level.keys().filter(|id| matches!(id, Id::Text(_)) == texts);
            return u16::try_from(ids.count()).map_err(|_| error("too many resources"));
        };
        self.content.extend_from_slice(&[0; 12]);
        self.content.extend_from_slice(&count(true)?.to_le_bytes());
        self.content.extend_from_slice(&count(false)?.to_le_bytes());
        let entries = self.content.len();
        for id in level.keys() {
            let number = match id {
                Id::Number(number) => u32::from(*number),
                Id::Text(text) => {
                    self.texts.push((self.content.len(), text));
                    0
                }
            };
            self.content.extend_from_slice(&number.to_le_bytes());
            self.content.extend_from_slice(&[0; 4]);
        }
        return Ok(entries);
    }

    /// Makes an entry lead to what is added next.
    fn link(&mut self, entries: usize, index: usize, mark: u32) -> Result<()> {
        let target = word(self.content.len())? | mark;
        return write_u32(&mut self.content, entries + 8 * index + 4, target.into());
    }
}

/// The content of a resource section at `address`.
fn encode(tree: &Tree, address: u64) -> Result<Vec<u8>> {
    let mut writer = Writer::default();
    let types = writer.table(tree)?;
    let mut names = Vec::new();
    for (index, level) in tree.values().enumerate() {
        writer.link(types, index, IS_DIRECTORY)?;
        names.push((writer.table(level)?, level));
    }
    let mut languages = Vec::new();
    for (entries, level) in names {
        for (index, level) in level.values().enumerate() {
            writer.link(entries, index, IS_DIRECTORY)?;
            languages.push((writer.table(level)?, level));
        }
    }
    let mut resources = Vec::new();
    for (entries, level) in languages {
        for (index, resource) in level.values().enumerate() {
            writer.link(entries, index, 0)?;
            resources.push((writer.content.len(), resource));
            writer.content.extend_from_slice(&[0; 16]);
        }
    }
    let Writer { mut content, texts } = writer;
    for (entry, text) in texts {
        let offset = word(content.len())? | IS_TEXT;
        write_u32(&mut content, entry, offset.into())?;
        let length = u16::try_from(text.len()).map_err(|_| error("resource name too long"))?;
        content.extend_from_slice(&length.to_le_bytes());
        content.extend(text.iter().flat_map(|unit| unit.to_le_bytes()));
    }
    let size: usize = resources
        .iter()
        .map(|(_, resource)| resource.data.len() + DATA_ALIGNMENT)
        .sum();
    content.reserve(size);
    for (entry, resource) in resources {
        content.resize(content.len().next_multiple_of(DATA_ALIGNMENT), 0);
        let fields = [
            address + content.len() as u64,
            resource.data.len() as u64,
            resource.code_page.into(),
        ];
        for (index, field) in fields.into_iter().enumerate() {
            write_u32(&mut content, entry + 4 * index, word(field)?.into())?;
        }
        content.extend_from_slice(&resource.data);
    }
    return Ok(content);
}

/// Adds a resource section that has the encrypted resources next to those in
/// the open. Returns how many were encrypted, and nothing if none were.
pub fn restore(pe: &Pe) -> Result<Option<(Pe, usize)>> {
    let image = pe.memory_image()?;
    let Some((key, hidden)) = find_hidden(pe, &image) else {
        return Ok(None);
    };
    let count = hidden.len();
    let mut tree = open_resources(pe, &image);
    for Hidden {
        path,
        data,
        code_page,
    } in hidden
    {
        let data = decrypt(&image[data], key);
        insert(&mut tree, path, Resource { code_page, data });
    }
    drop(image);
    let address = pe.next_section_rva()?;
    let content = encode(&tree, address)?;
    drop(tree);
    if address + content.len() as u64 > IMAGE_LIMIT {
        return Err(error("the file would become too large"));
    }
    // What follows the last section stays at the end of the file.
    let overlay = pe.overlay();
    let mut data = pe.data.to_vec();
    data.truncate(data.len() - overlay.len());
    let flags = IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ;
    let mut data = Pe::parse(data)?
        .append_section(SECTION_NAME, &content, flags)?
        .take_data();
    data.extend_from_slice(&overlay);
    let headers = headers_mut(&mut data)?;
    let directory = headers
        .directories
        .get_mut(IMAGE_DIRECTORY_ENTRY_RESOURCE)
        .ok_or_else(|| error("no resource directory"))?;
    directory.virtual_address.set(LE, word(address)?);
    directory.size.set(LE, word(content.len())?);
    return Ok(Some((Pe::parse(data)?, count)));
}

#[cfg(test)]
mod tests {
    use std::time::{Duration, Instant};

    use object::pe::IMAGE_DIRECTORY_ENTRY_RESOURCE;

    use super::*;
    use crate::arch::{BIT32, BIT64};
    use crate::testing::{hidden_resources, Folder, PeBuilder, CODE, DATA};

    const KEY: u32 = 0x0A19_1C93;

    fn text(text: &str) -> Id {
        return Id::Text(text.encode_utf16().collect());
    }

    fn listed(tree: &Tree) -> Vec<(Id, Id, Id, Vec<u8>)> {
        let mut resources = Vec::new();
        for (kind, names) in tree {
            for (name, languages) in names {
                for (language, resource) in languages {
                    let path = (kind.clone(), name.clone(), language.clone());
                    resources.push((path.0, path.1, path.2, resource.data.clone()));
                }
            }
        }
        return resources;
    }

    /// The resources that Windows finds in a file.
    fn found(pe: &Pe) -> Vec<(Id, Id, Id, Vec<u8>)> {
        return listed(&open_resources(pe, &pe.memory_image().unwrap()));
    }

    fn manifest() -> Tree {
        let mut tree = Tree::new();
        let resource = Resource {
            code_page: 0,
            data: b"<assembly/>".to_vec(),
        };
        let path = [Id::Number(24), Id::Number(1), Id::Number(1033)];
        insert(&mut tree, path, resource);
        return tree;
    }

    /// A file with a manifest in the open and `resources` in the section
    /// of the protector.
    fn protected(resources: &[(&str, &str, u16, &[u8])]) -> PeBuilder {
        let mut builder = PeBuilder::new(&BIT64);
        builder.section(".text", CODE, &[0xC3]);
        let address = builder.next_rva();
        let content = encode(&manifest(), address).unwrap();
        builder.section(".rsrc", DATA, &content);
        let size = content.len() as u64;
        builder.directory(IMAGE_DIRECTORY_ENTRY_RESOURCE, address, size);
        let mut content = vec![0x90; 0x123];
        let address = builder.next_rva() + content.len() as u64;
        content.extend(hidden_resources(KEY, address, resources));
        builder.section(".vmp0", CODE, &content);
        return builder;
    }

    #[test]
    fn hidden_resources_come_back_beside_the_others() {
        let long: Vec<u8> = (0..1000u32).map(|index| (index * 7) as u8).collect();
        let builder = protected(&[
            ("CONFIG", "MAIN", 0, b"by text"),
            ("CONFIG", "#7", 1033, b"mixed"),
            ("#10", "SECOND", 1033, b""),
            ("#10", "#305", 1031, b"german"),
            ("#10", "#305", 1033, &long),
        ]);
        let pe = Pe::parse(builder.build()).unwrap();
        let (restored, count) = restore(&pe).unwrap().unwrap();
        assert_eq!(count, 5);
        let number = Id::Number;
        let expected = [
            (text("CONFIG"), text("MAIN"), number(0), b"by text".to_vec()),
            (text("CONFIG"), number(7), number(1033), b"mixed".to_vec()),
            (number(10), text("SECOND"), number(1033), Vec::new()),
            (number(10), number(305), number(1031), b"german".to_vec()),
            (number(10), number(305), number(1033), long),
            (number(24), number(1), number(1033), b"<assembly/>".to_vec()),
        ];
        assert_eq!(found(&restored), expected);
        // The rest of the file is as before.
        let before = pe.sections.len();
        assert_eq!(restored.sections.len(), before + 1);
        assert_eq!(restored.sections[before].name_text(), ".rsrc");
        for (section, old) in restored.sections.iter().zip(&pe.sections) {
            assert_eq!(restored.section_data(section), pe.section_data(old));
        }
    }

    /// Windows itself reads the result, which it maps without running it.
    #[cfg(windows)]
    #[test]
    fn windows_finds_the_restored_resources() {
        use std::ffi::c_void;
        use std::os::windows::ffi::OsStrExt;

        #[link(name = "kernel32")]
        extern "system" {
            fn LoadLibraryExW(path: *const u16, file: *mut c_void, flags: u32) -> *mut c_void;
            fn FreeLibrary(module: *mut c_void) -> i32;
            fn FindResourceExW(
                module: *mut c_void,
                kind: *const u16,
                name: *const u16,
                language: u16,
            ) -> *mut c_void;
            fn SizeofResource(module: *mut c_void, resource: *mut c_void) -> u32;
            fn LoadResource(module: *mut c_void, resource: *mut c_void) -> *const u8;
        }
        const AS_DATA: u32 = 2;

        let long: Vec<u8> = (0..5000u32).map(|index| (index * 3) as u8).collect();
        let resources: [(&str, &str, u16, &[u8]); 5] = [
            ("CONFIG", "MAIN", 0, b"by text"),
            ("CONFIG", "#7", 1033, b"mixed"),
            ("#10", "SECOND", 1033, b"x"),
            ("#10", "#305", 1031, b"german"),
            ("#10", "#305", 1033, &long),
        ];
        let pe = Pe::parse(protected(&resources).build()).unwrap();
        let (restored, _) = restore(&pe).unwrap().unwrap();
        let folder = Folder::new("resources");
        let file = folder.join("library.dll");
        std::fs::write(&file, restored.data.as_slice()).unwrap();
        let wide = |text: &std::ffi::OsStr| text.encode_wide().chain([0]).collect::<Vec<u16>>();
        let path = wide(file.as_os_str());
        let module = unsafe { LoadLibraryExW(path.as_ptr(), std::ptr::null_mut(), AS_DATA) };
        let manifest: (&str, &str, u16, &[u8]) = ("#24", "#1", 1033, b"<assembly/>");
        let mut read = Vec::new();
        for (kind, name, language, _) in resources.iter().chain([&manifest]) {
            // Windows knows the `#10` notation for numbers as well.
            let (kind, name) = (wide(kind.as_ref()), wide(name.as_ref()));
            read.push(unsafe {
                let found = FindResourceExW(module, kind.as_ptr(), name.as_ptr(), *language);
                let size = SizeofResource(module, found) as usize;
                let data = LoadResource(module, found);
                (!found.is_null() && !data.is_null())
                    .then(|| std::slice::from_raw_parts(data, size).to_vec())
            });
        }
        unsafe { FreeLibrary(module) };
        assert!(!module.is_null());
        for ((.., data), read) in resources.iter().chain([&manifest]).zip(read) {
            assert_eq!(read.as_deref(), Some(*data));
        }
    }

    #[test]
    fn both_widths_keep_the_same_directory() {
        let resources: [(&str, &str, u16, &[u8]); 1] = [("#10", "#1", 0, b"data")];
        for arch in [&BIT64, &BIT32] {
            let mut builder = PeBuilder::new(arch);
            let content = hidden_resources(KEY, builder.next_rva(), &resources);
            builder.section(".vmp0", CODE, &content);
            let pe = Pe::parse(builder.build()).unwrap();
            let (restored, count) = restore(&pe).unwrap().unwrap();
            assert_eq!((count, found(&restored).len()), (1, 1));
            // There is nothing left to do in the result, although the
            // encrypted copy is still there.
            let (again, _) = restore(&restored).unwrap().unwrap();
            assert_eq!(found(&again), found(&restored));
        }
    }

    #[test]
    fn a_directory_that_makes_no_sense_is_left_alone() {
        let resources: [(&str, &str, u16, &[u8]); 2] =
            [("#10", "TWO", 0, b"first"), ("#10", "#1", 0, b"second")];
        let mut builder = PeBuilder::new(&BIT64);
        let address = builder.next_rva();
        let content = hidden_resources(KEY, address, &resources);
        builder.section(".vmp0", CODE, &content);
        let good = Pe::parse(builder.build()).unwrap();
        assert!(restore(&good).unwrap().is_some());

        // The size of the first data, which is behind the tables.
        let sizes = [0x7FFF_FFFFu32, 0xFFFF_FFFF];
        let entry = content
            .windows(4)
            .position(|bytes| bytes == (5 ^ KEY).to_le_bytes())
            .unwrap();
        for size in sizes {
            let mut broken = content.clone();
            broken[entry..entry + 4].copy_from_slice(&(size ^ KEY).to_le_bytes());
            let mut builder = PeBuilder::new(&BIT64);
            builder.section(".vmp0", CODE, &broken);
            let pe = Pe::parse(builder.build()).unwrap();
            assert!(restore(&pe).unwrap().is_none());
        }
        // Cut off anywhere, it is no directory either.
        for length in (0..entry + 12).step_by(3) {
            let mut builder = PeBuilder::new(&BIT64);
            builder.section(".vmp0", CODE, &content[..length.max(1)]);
            let pe = Pe::parse(builder.build()).unwrap();
            assert!(restore(&pe).unwrap().is_none(), "{} bytes", length);
        }
    }

    #[test]
    fn a_protected_file_inside_of_data_is_not_taken_for_this_one() {
        let resources: [(&str, &str, u16, &[u8]); 1] = [("#10", "#1", 0, b"data")];
        let mut builder = PeBuilder::new(&BIT64);
        builder.section(".text", CODE, &[0xC3]);
        let content = hidden_resources(KEY, builder.next_rva(), &resources);
        builder.section(".rdata", DATA, &content);
        let pe = Pe::parse(builder.build()).unwrap();
        assert!(restore(&pe).unwrap().is_none());
    }

    #[test]
    fn data_behind_the_sections_stays_at_the_end() {
        let builder = protected(&[("#10", "#1", 0, b"data")]);
        let mut file = builder.build();
        file.extend_from_slice(b"an archive");
        let pe = Pe::parse(file).unwrap();
        let (restored, _) = restore(&pe).unwrap().unwrap();
        assert_eq!(restored.overlay(), b"an archive");
        assert!(restored.data.ends_with(b"an archive"));
        assert_eq!(found(&restored).len(), 2);
    }

    #[test]
    fn code_that_looks_like_directories_is_passed_quickly() {
        // Every block could start a directory with texts as types, which was
        // only given up after thousands of characters for each possible key.
        let mut state = 1u32;
        let mut next = || {
            state = state.wrapping_mul(1_103_515_245).wrapping_add(12_345);
            return state >> 8;
        };
        let mut content: Vec<u8> = Vec::new();
        for _ in 0..0x800 {
            let key = next() << 8 | next() & 0xFF;
            let counts = [next() & 0xFF, next() & 0xFFFF];
            let entry = [IS_TEXT | next() & 0x3FFF, IS_DIRECTORY | next()];
            for word in counts.into_iter().chain(entry) {
                content.extend((word ^ key).to_le_bytes());
            }
        }
        let mut builder = PeBuilder::new(&BIT64);
        builder.section(".vmp0", CODE, &content);
        let pe = Pe::parse(builder.build()).unwrap();
        let started = Instant::now();
        assert!(restore(&pe).unwrap().is_none());
        assert!(started.elapsed() < Duration::from_secs(5));
    }

    #[test]
    fn names_that_share_a_long_text_are_not_all_read() {
        let count = 0x400u32;
        let mut table = vec![0u8; 12];
        table.extend([0, 4, 0, 0]);
        for _ in 0..count {
            table.extend((IS_TEXT | (16 + 8 * count)).to_le_bytes());
            table.extend(IS_DIRECTORY.to_le_bytes());
        }
        table.extend([0xFF; 2]);
        table.extend([b'A', 0].repeat(0xFFFF));
        let section = ResourceDirectory::new(&table);
        let mut left = ENTRY_LIMIT;
        let names = children(section, section.root().ok(), &mut left);
        let size: usize = names.iter().map(|(id, _)| id.size()).sum();
        assert!(size <= 2 * LONG_TEXT * ENTRY_LIMIT, "{} bytes", size);
        assert!(!names.is_empty());
    }

    #[test]
    fn a_table_that_leads_to_itself_ends() {
        // Every entry of the only table leads back to that table.
        let count = 0x400u32;
        let mut words = vec![0, count];
        for index in 0..count {
            words.extend([index, IS_DIRECTORY]);
        }
        let content: Vec<u8> = words
            .iter()
            .flat_map(|word| (word ^ KEY).to_le_bytes())
            .collect();
        let mut builder = PeBuilder::new(&BIT64);
        builder.section(".vmp0", CODE, &content);
        let pe = Pe::parse(builder.build()).unwrap();
        assert!(restore(&pe).unwrap().is_none());

        // The same in the open, where the last level is no data.
        let mut table = vec![0u8; 12];
        table.extend([0, 0, 0, 4]);
        for index in 0..count {
            table.extend(index.to_le_bytes());
            table.extend(IS_DIRECTORY.to_le_bytes());
        }
        let mut builder = PeBuilder::new(&BIT64);
        let address = builder.section(".rsrc", DATA, &table);
        builder.directory(IMAGE_DIRECTORY_ENTRY_RESOURCE, address, table.len() as u64);
        let pe = Pe::parse(builder.build()).unwrap();
        assert!(found(&pe).is_empty());
    }
}
