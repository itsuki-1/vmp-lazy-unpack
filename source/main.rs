use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{SystemTime, UNIX_EPOCH};

use vmp_unpack::error::{error, Error, Result};
use vmp_unpack::run::{detect_arch, project_root, report_path, run, Options};

const USAGE: &str = r"vmp-unpack INPUT [OUTPUT] [OPTIONS]

Unpacks Windows programs and dlls protected with VMProtect 3 by emulating them.

  INPUT            the protected file, 64 or 32 bit
  OUTPUT           file or folder for the result, by default the output folder
                   of the project, where a name without a folder goes as well

  --imports_only   repair the imports of a file that is not packed (any more),
                   and put back its encrypted resources
  --keep_entry     leave the entry point of the packer in the header
  --single_step    look at every block, which is slower but catches more
  --verbose        write every modelled call to scratch\trace_*\events.jsonl
  --32bit          not needed any more, the file tells
  --help           show this text";

struct Arguments {
    input: PathBuf,
    output: Option<String>,
    verbose: bool,
    single_step: bool,
    imports_only: bool,
    keep_entry: bool,
}

/// Returns nothing when the usage was asked for.
fn parse_arguments(
    arguments: impl Iterator<Item = String>,
) -> std::result::Result<Option<Arguments>, String> {
    let mut positionals = Vec::new();
    let mut unknown = Vec::new();
    let (mut verbose, mut single_step, mut imports_only) = (false, false, false);
    let mut keep_entry = false;
    for argument in arguments {
        match argument.as_str() {
            "--help" | "-h" | "/?" => return Ok(None),
            "--32bit" => {}
            "--verbose" => verbose = true,
            "--single_step" => single_step = true,
            "--imports_only" | "--only_imports" => imports_only = true,
            "--keep_entry" => keep_entry = true,
            flag if flag.starts_with('-') && flag.len() > 1 => unknown.push(argument),
            _ if positionals.len() < 2 => positionals.push(argument),
            _ => unknown.push(argument),
        }
    }
    if !unknown.is_empty() {
        return Err(format!("unrecognized arguments {}", unknown.join(" ")));
    }
    if positionals.is_empty() {
        return Err(format!("missing input path\n\n{}", USAGE));
    }
    return Ok(Some(Arguments {
        input: PathBuf::from(&positionals[0]),
        output: positionals.get(1).cloned(),
        verbose,
        single_step,
        imports_only,
        keep_entry,
    }));
}

fn output_path(arguments: &Arguments, input: &Path, directory: &Path) -> Result<PathBuf> {
    let suffix = input.extension().map_or(".bin".to_string(), |extension| {
        format!(".{}", extension.to_string_lossy())
    });
    let stem = input
        .file_stem()
        .map(|stem| stem.to_string_lossy().to_string())
        .unwrap_or_default();
    let tag = if arguments.imports_only {
        "imports"
    } else {
        "unpacked"
    };
    let default_name = format!("{}_{}{}", stem, tag, suffix);
    let Some(requested) = &arguments.output else {
        return Ok(std::path::absolute(directory)?.join(default_name));
    };
    let path = Path::new(requested);
    if path.is_dir() || requested.ends_with(['/', '\\']) {
        return Ok(std::path::absolute(path)?.join(default_name));
    }

    let mut name = path
        .file_name()
        .map(|name| name.to_string_lossy().into_owned())
        .ok_or_else(|| error("output has no filename"))?;
    if name.ends_with([' ', '.']) || name.contains(['<', '>', ':', '"', '|', '?', '*', '\0']) {
        return Err(error("invalid output filename"));
    }
    let base = name.split('.').next().unwrap_or_default().to_uppercase();
    let reserved = ["CON", "PRN", "AUX", "NUL"].contains(&base.as_str())
        || (base.len() == 4
            && (base.starts_with("COM") || base.starts_with("LPT"))
            && matches!(base.as_bytes()[3], b'1'..=b'9'));
    if reserved {
        return Err(error("reserved windows output filename"));
    }
    if Path::new(&name).extension().is_none() {
        name.push_str(&suffix);
    }
    let parent = path
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or(directory);
    Ok(std::path::absolute(parent)?.join(name))
}

fn unusable(path: &Path, failure: std::io::Error) -> Error {
    return error(format!("cannot write {}, {}", path.display(), failure));
}

/// Opens a file for writing. One that is not there yet is made for a moment.
fn check_writable(path: &Path) -> Result<()> {
    let missing = !path.exists();
    std::fs::OpenOptions::new()
        .write(true)
        .create_new(missing)
        .open(path)
        .map_err(|failure| unusable(path, failure))?;
    if missing {
        std::fs::remove_file(path)?;
    }
    return Ok(());
}

/// Finds out before the emulation that the result cannot be written, and
/// keeps it from replacing the input.
fn check_output(input: &Path, output: &Path) -> Result<()> {
    if let Some(parent) = output.parent() {
        std::fs::create_dir_all(parent).map_err(|failure| unusable(output, failure))?;
    }
    let report = report_path(output);
    if !output.exists() {
        check_writable(output)?;
        return check_writable(&report);
    }
    let same = || error("the output would replace the input");
    if std::fs::canonicalize(input)? == std::fs::canonicalize(output)? {
        return Err(same());
    }
    let existing = std::fs::OpenOptions::new()
        .write(true)
        .open(output)
        .map_err(|failure| unusable(output, failure))?;
    // A second hard link has a path of its own, but it leads to one file, and
    // that cannot be locked twice.
    let original = std::fs::File::open(input)?;
    if original.try_lock().is_ok()
        && matches!(existing.try_lock(), Err(std::fs::TryLockError::WouldBlock))
    {
        return Err(same());
    }
    return check_writable(&report);
}

fn trace_directory() -> Result<PathBuf> {
    let millis = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_millis();
    return Ok(std::env::current_dir()?
        .join("scratch")
        .join(format!("trace_{}", millis)));
}

fn execute(arguments: &Arguments) -> Result<()> {
    let input = std::path::absolute(&arguments.input)?;
    let unreadable = |failure: Error| error(format!("{}, {}", input.display(), failure.0));
    let arch = detect_arch(&input).map_err(unreadable)?;
    let root = project_root();
    let output = output_path(arguments, &input, &root.join("output"))?;
    check_output(&input, &output)?;
    let trace = arguments.verbose.then(trace_directory).transpose()?;
    return run(&Options {
        input: &input,
        output: &output,
        trace: trace.as_deref(),
        project_root: &root,
        arch,
        single_step: arguments.single_step,
        imports_only: arguments.imports_only,
        keep_entry: arguments.keep_entry,
    });
}

fn main() -> ExitCode {
    // A file name on Windows does not have to be valid text.
    let arguments = std::env::args_os().map(|argument| argument.to_string_lossy().into_owned());
    let arguments = match parse_arguments(arguments.skip(1)) {
        Ok(Some(arguments)) => arguments,
        Ok(None) => {
            println!("{}", USAGE);
            return ExitCode::SUCCESS;
        }
        Err(message) => {
            eprintln!("{}", message);
            return ExitCode::from(2);
        }
    };
    if let Err(failure) = execute(&arguments) {
        eprintln!("{}", failure.0);
        return ExitCode::from(1);
    }
    return ExitCode::SUCCESS;
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(arguments: &[&str]) -> std::result::Result<Option<Arguments>, String> {
        return parse_arguments(arguments.iter().map(|argument| argument.to_string()));
    }

    fn folder(name: &str) -> PathBuf {
        let folder = std::env::temp_dir()
            .join(format!("vmp-unpack-test-{}-{}", std::process::id(), name));
        std::fs::create_dir_all(&folder).unwrap();
        return folder;
    }

    #[test]
    fn flags_can_stand_anywhere() {
        let arguments = parse(&["--32bit", "in.exe", "--keep_entry", "out.exe", "--imports_only"]);
        let arguments = arguments.unwrap().unwrap();
        assert_eq!(arguments.input, PathBuf::from("in.exe"));
        assert_eq!(arguments.output.as_deref(), Some("out.exe"));
        assert!(arguments.keep_entry && arguments.imports_only && !arguments.verbose);
    }

    #[test]
    fn mistakes_are_named() {
        assert!(parse(&["in.exe", "--help"]).unwrap().is_none());
        assert!(parse(&[]).err().unwrap().starts_with("missing input path"));
        assert_eq!(
            parse(&["in.exe", "out.exe", "third", "--nope"]).err().unwrap(),
            "unrecognized arguments third --nope"
        );
    }

    #[test]
    fn the_input_is_never_the_output() {
        let folder = folder("same");
        let input = folder.join("sample.exe");
        std::fs::write(&input, b"original").unwrap();
        let requested = folder.join("sample").display().to_string();
        let arguments = parse(&["sample.exe", &requested]).unwrap().unwrap();
        let output = output_path(&arguments, &input, &folder).unwrap();
        assert_eq!(output, input);
        assert!(check_output(&input, &output).is_err());
        assert!(check_output(&input, &folder.join("SAMPLE.EXE")).is_err() || cfg!(not(windows)));
        let link = folder.join("link.exe");
        std::fs::hard_link(&input, &link).unwrap();
        assert!(check_output(&input, &link).is_err());
        let earlier = folder.join("earlier.exe");
        std::fs::write(&earlier, b"result").unwrap();
        assert!(check_output(&input, &earlier).is_ok());
        assert!(check_output(&input, &folder.join("new").join("other.exe")).is_ok());
        assert_eq!(std::fs::read(&input).unwrap(), b"original");
        std::fs::remove_dir_all(&folder).unwrap();
    }

    #[test]
    fn files_that_cannot_be_written_are_named_before_the_run() {
        let folder = folder("unusable");
        let input = folder.join("sample.exe");
        std::fs::write(&input, b"original").unwrap();
        let output = folder.join("out.exe");
        assert!(check_output(&input, &output).is_ok());
        // Something else is in the place of the list of imports.
        std::fs::create_dir(folder.join("out.exe.imports.json")).unwrap();
        let message = check_output(&input, &output).err().unwrap().0;
        assert!(message.contains("out.exe.imports.json"), "{}", message);
        // No file can be made with such a name.
        let endless = folder.join(format!("{}.exe", "x".repeat(300)));
        assert!(check_output(&input, &endless).is_err());
        assert_eq!(std::fs::read_dir(&folder).unwrap().count(), 2);
        std::fs::remove_dir_all(&folder).unwrap();
    }
}
