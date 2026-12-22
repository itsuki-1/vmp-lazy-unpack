use std::fs::{self, File};
use std::io::Write;
use std::path::Path;

use serde::Serialize;

use crate::error::{error, Result};
use crate::log::console;
use crate::report::Event;

pub struct Diagnostics {
    events: File,
}

#[derive(Serialize)]
struct Row<'a> {
    kind: &'static str,
    event: &'a Event,
}

impl Diagnostics {
    pub fn create(directory: &Path) -> Result<Diagnostics> {
        let path = directory.join("events.jsonl");
        let events = fs::create_dir_all(directory)
            .and_then(|()| File::create(&path))
            .map_err(|failure| error(format!("cannot write {}, {}", path.display(), failure)))?;
        console(&format!("tracing to {}", directory.display()));
        return Ok(Diagnostics { events });
    }

    pub fn record(&self, event: &Event) -> Result<()> {
        let mut line = serde_json::to_string(&Row {
            kind: "event",
            event,
        })?;
        line.push('\n');
        (&self.events).write_all(line.as_bytes())?;
        return Ok(());
    }
}
