$ErrorActionPreference = "Stop"
if (-not (Get-Command cargo -ErrorAction SilentlyContinue)) {
    $cargoBin = Join-Path $env:USERPROFILE ".cargo\bin"
    if (Test-Path (Join-Path $cargoBin "cargo.exe")) {
        $env:PATH = "$cargoBin;$env:PATH"
    }
}
Push-Location $PSScriptRoot
try {
    # An own target directory, so that what gets copied is what was built.
    cargo build --release --target-dir artifacts
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    New-Item -ItemType Directory -Force build | Out-Null
    Copy-Item artifacts\release\vmp-unpack.exe build\vmp-unpack.exe -Force
} finally {
    Pop-Location
}
Write-Output (Join-Path $PSScriptRoot "build\vmp-unpack.exe")
