# Prefer a project-local toolchain only if it exists. Otherwise use elan on PATH.
$localElan = Join-Path $PSScriptRoot '.tools/elan'
$leanBin = Join-Path $localElan 'bin'
if (Test-Path -LiteralPath $leanBin -PathType Container) {
    $env:ELAN_HOME = $localElan
    $env:Path = $leanBin + [IO.Path]::PathSeparator + $env:Path
}
if (-not (Get-Command lake -ErrorAction SilentlyContinue)) {
    throw 'Install Lean via elan and ensure lake is on PATH.'
}
