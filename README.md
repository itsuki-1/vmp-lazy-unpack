# vmp-lazy-unpack<br>[![@x86rc](https://img.shields.io/badge/%40x86rc-000000?style=flat&logo=x&logoColor=white)](https://x.com/x86rc)

An emulation-based unpacker and import resolver for Windows (x64, x32) VMProtect 3.x binaries.

The project started as a script used to unpack VMProtect 3 in our devirtualization pipeline. It does this without the need to attach a debugger or dump live.

## How

The project uses [x86rc-emu](https://github.com/x86rc/x86rc-emu), our purpose built blazing fast x86 emulator, to emulate VMProtect's unpacker and import resolver.

- The project ships with a catalog of Windows dll exports pinned to a specific Windows build.
- The binary is mapped with a simulated Windows process.
- Emulation starts at the entry point, handling api and syscalls while tracking restored code and resolved imports.
- When execution first enters restored code, the image is dumped from the emulated memory.
- The IAT is rebuilt from collected meta, recognized import stubs are patched, exception tables are fixed.
- Emulation then runs on, through the runtime VMProtect may set up first, until the program itself is entered. That address becomes the entry point of the output.
- Resources that VMProtect encrypted are put back into the file. The calls that look for them went to its own runtime, they become the original imports again.

An input that is a loader of its own, which decrypts a protected payload and maps it by hand, is followed into the payload. The output is the unpacked payload. A loader can be an ordinary program: its C runtime runs in the emulator too, a dynamic one (`ucrtbase`, `vcruntime140`, `msvcrt`) with the dlls next to it or those of this system.

## Building

To build install the rust toolchain (1.89 or newer) then run:

```powershell
.\build.ps1
```

Optionally put vmp-unpack on your path globally:

```powershell
cargo install --path .
```

To use the program on another computer copy the `catalog` folder next to it.

## Usage

For normal unpacking + import fixups run:

```powershell
vmp-unpack "C:\path\file.exe"
```

32bit files are recognized by themselves, `--32bit` is accepted but no longer needed. Keep the dlls the program ships with next to it, their exports are read from there.

To fix imports on an already unpacked bin:

```powershell
vmp-unpack "C:\path\file.bin" --imports_only
```

To choose output name/path:

```powershell
vmp-unpack "C:\path\input.exe" "C:\path\output.bin"
```

Without one, or with a name and no folder, the result goes to the `output` folder of the project. The input is never overwritten, an earlier result is.

| Option | |
| --- | --- |
| `--imports_only` | repair the imports of a file that is not packed, and put back its encrypted resources |
| `--keep_entry` | leave the entry point of the packer in the header |
| `--single_step` | look at every block, slower but catches more unusual unpackers |
| `--verbose` | write every modelled call to `scratch\trace_*\events.jsonl` in the current folder |

## Output

- The unpacked file. It starts at the original entry point and is fixed to the address it was dumped at, since its pointers are already relocated. `--imports_only` leaves the entry point alone and fixes the file to its address as well, for the same reason.
    - `.heapdmp` holds memory the unpacker allocated and the program refers to.
    - `.idata` holds the rebuilt import table. Without `.heapdmp` that is at the end of the last section of the input.
    - A second `.rsrc` holds all resources, if some were encrypted.
    - `.devirt` holds what devirtualization needs to know about the run.
    - Data behind the last section of the input, like the files of an installer, follows at the end.
- `<name>.imports.json` with the original entry point, the one of the packer, every import with its address in the IAT, and the protected calls that stay unresolved. After `--imports_only` it has the slots that lead to each import instead of the entry points.

## When it stops

The message says what ended the emulation and where. There is no time limit, a file that waits for something that never happens keeps the tool running until Ctrl+C.

- `unknown_import` or `syscall` with a name: the file calls something that is not modelled yet. The models are in `source/api`.
- `guest_hard_error` or a dialog text: VMProtect itself gave up, the text is what it would have shown.
- `no mapped payload found`: the file starts in code of its own and never led to a packed one. If it is unpacked already use `--imports_only`.
- `original entry not found`: the dump is complete, but still starts at the packer.
- `restored after the dump`: the packer ran restored code before it was done, so the dump lacks code and still starts at the packer.
- `the imports in it were not rebuilt` or `the encrypted resources are not in it`: the file is written without them.

## Notes

- Only supports Windows x86 (64-bit, 32-bit). Tested against VMProtect 3.4, 3.9, 3.10, 3.11 and 3.12.
- This will not devirtualize code.
- This will not resolve external calls inside virtualized functions automatically. These recovered imports are included in IAT for later lifting.

## Tests

```powershell
cargo test
```

The tests need no samples. They compare the instructions the emulator leaves to us with the real processor, the text functions with the real Windows ones, and unpack small programs with a packer made up on the spot.

## Python version in this fork

This fork also includes the Python unpacker and its fork-specific fixes. The sections above describe the Rust version only. Run these commands from the repository root.

```powershell
py -m pip install -e .
py -m unpack "C:\path\file.exe"
```

The `vmp-unpack` command runs the Rust version.

---

<p align="center">
  Want to chat about deobfuscation or reverse engineering?<br><br>
  <a href="https://discord.gg/Dvcj2qQVsg">
    <img src="https://img.shields.io/badge/Find%20us%20here%20too-5865F2?style=for-the-badge&amp;logo=discord&amp;logoColor=white" alt="Find us here too">
  </a>
</p>
