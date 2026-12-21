$ErrorActionPreference = 'Stop'
Push-Location $PSScriptRoot
try {
    . .\Activate-Lean.ps1
    python -m hot100.extract
    if ($LASTEXITCODE -ne 0) { throw 'Python AST extraction mismatch' }
    lake build CodewithProve.Hot100
    if ($LASTEXITCODE -ne 0) { throw 'Lean build failed' }
    python -m hot100.audit
    if ($LASTEXITCODE -ne 0) { throw 'Lean coverage or assumption audit failed' }
    python -m hot100.report
    if ($LASTEXITCODE -ne 0) { throw 'Proof index mismatch' }
    python -m hot100.differential
    if ($LASTEXITCODE -ne 0) { throw 'Python / Lean mismatch' }
    python -m hot100.check
    if ($LASTEXITCODE -ne 0) { throw 'Hot 100 regression tests failed' }
    python -m unittest test_three_sum
    if ($LASTEXITCODE -ne 0) { throw 'Three Sum tests failed' }
} finally {
    Pop-Location
}

