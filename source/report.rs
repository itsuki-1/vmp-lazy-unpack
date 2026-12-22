use std::fmt::{self, Write};

use serde::{Serialize, Serializer};
use serde_json::{Map, Value};

pub type Object = Map<String, Value>;

pub fn to_object(value: impl Serialize) -> Object {
    let Ok(Value::Object(object)) = serde_json::to_value(value) else {
        return Object::new();
    };
    return object;
}

pub struct Hex(pub u64);

impl fmt::Display for Hex {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        return write!(formatter, "{:#x}", self.0);
    }
}

impl Serialize for Hex {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        return serializer.collect_str(self);
    }
}

pub fn hex(value: u64) -> Value {
    return Value::from(Hex(value).to_string());
}

pub fn bytes_value(data: &[u8]) -> Value {
    let mut text = String::with_capacity(data.len() * 2);
    for byte in data {
        let _ = write!(text, "{:02x}", byte);
    }
    return Value::String(text);
}

#[derive(Clone, Debug)]
pub struct ModuleImage {
    pub name: String,
    pub base: u64,
    pub size: u32,
    pub entry: u64,
    pub path: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum EventKind {
    UnhandledInterrupt,
    SingleStepUnsupported,
    SingleStepDispatch,
    SingleStepReturn,
    SingleStepUnwind,
    ImportStubError,
    GuestHardError,
    UnknownImport,
    ImportStub,
    ModuleExit,
    ProcessExit,
    MappedImageEntry,
    Cpuid,
    Syscall,
    PebMemoryRead,
    EmulationReachedUnpackedEntry,
    OriginalEntry,
    PassedOnCall,
    UnrestoredCodeEntry,
    InvalidMemory,
    UnsupportedSyscallMode,
}

impl EventKind {
    pub fn name(&self) -> String {
        return match serde_json::to_value(self) {
            Ok(Value::String(name)) => name,
            _ => String::new(),
        };
    }
}

#[derive(Serialize)]
pub struct Event {
    pub kind: EventKind,
    pub address: u64,
    pub instruction_count: u64,
    pub details: Object,
}

impl Event {
    /// One line with what someone needs to know when this ended a run.
    pub fn describe(&self) -> String {
        const CAUSES: [&str; 11] = [
            "import_name",
            "syscall_names",
            "information_class",
            "requested_section",
            "interrupt",
            "target",
            "memory_address",
            "unicode_parameters",
            "dialog_text",
            "exit_code",
            "error",
        ];
        let mut text = format!("{} at 0x{:x}", self.kind.name(), self.address);
        for cause in CAUSES {
            let value = match self.details.get(cause) {
                None | Some(Value::Null) => continue,
                Some(Value::Number(number)) if number.as_u64() == Some(self.address) => continue,
                Some(Value::Number(number)) => format!("0x{:x}", number.as_u64().unwrap_or(0)),
                Some(Value::String(value)) => value.clone(),
                Some(Value::Array(values)) => values
                    .iter()
                    .map(|value| value.as_str().map_or(value.to_string(), str::to_string))
                    .collect::<Vec<String>>()
                    .join(", "),
                Some(value) => value.to_string(),
            };
            text.push_str(&format!(", {} {}", cause.replace('_', " "), value));
        }
        // Some of it comes from the program.
        return text.replace(char::is_control, " ");
    }
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    fn event(kind: EventKind, details: Value) -> Event {
        return Event {
            kind,
            address: 0x1234,
            instruction_count: 1,
            details: to_object(details),
        };
    }

    #[test]
    fn a_description_names_the_cause() {
        let details = json!({ "import_name": "kernel32.dll!FlsAlloc", "target": 0x1234 });
        assert_eq!(
            event(EventKind::UnknownImport, details).describe(),
            "unknown_import at 0x1234, import name kernel32.dll!FlsAlloc"
        );
        let details = json!({
            "syscall_names": ["NtOpenKey", "ZwOpenKey"], "information_class": 26, "result": null,
        });
        assert_eq!(
            event(EventKind::Syscall, details).describe(),
            "syscall at 0x1234, syscall names NtOpenKey, ZwOpenKey, information class 0x1a"
        );
        let details = json!({ "unicode_parameters": ["File\r\ncorrupted", "app.exe"] });
        assert_eq!(
            event(EventKind::GuestHardError, details).describe(),
            "guest_hard_error at 0x1234, unicode parameters File  corrupted, app.exe"
        );
    }
}
