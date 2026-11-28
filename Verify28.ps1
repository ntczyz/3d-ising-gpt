# Rebuild project-local proof dependencies before checking Joined28.
param(
    [string]$Mathlib = (Join-Path $env:TEMP 'ising-mathlib4-v4.8.0'),
    [string]$Lean = (Join-Path $env:TEMP 'IsingLean480/lean-4.8.0-windows/bin/lean.exe')
)
$ErrorActionPreference = 'Stop'
$dest = New-Item -ItemType Directory -Force (Join-Path $env:TEMP 'ising-round28-olean')
$dep = Get-ChildItem "$Mathlib/.lake/packages" -Directory | ForEach-Object {Join-Path $_.FullName '.lake/build/lib'}
$prior = $env:LEAN_PATH
try {
    $env:LEAN_PATH = (@($dest.FullName, "$Mathlib/.lake/build/lib")+$dep) -join [IO.Path]::PathSeparator
    if (!(Test-Path "$Mathlib/.lake/build/lib/Mathlib/Analysis/Calculus/Deriv/Inv.olean")) {
        Push-Location $Mathlib
        try {
            & $Lean -o .lake/build/lib/Mathlib/Analysis/Calculus/Deriv/Inv.olean Mathlib/Analysis/Calculus/Deriv/Inv.lean
            if ($LASTEXITCODE -ne 0) {throw 'Mathlib Deriv.Inv build failed'}
        } finally {Pop-Location}
    }
    Push-Location $PSScriptRoot
    try {
        foreach ($module in 'GibbsCap28','Octa28','OctaBins28','Joined28','RG28Square','RG28Coordinates') {
            & $Lean -o (Join-Path $dest.FullName "$module.olean") "$module.lean"
            if ($LASTEXITCODE -ne 0) {throw "$module failed verification"}
            Write-Output "$module verified"
        }
    } finally {Pop-Location}
} finally {$env:LEAN_PATH = $prior}


