param(
    [string]$Filter = "*"
)

$ErrorActionPreference = "Continue"
$root = Split-Path -Parent $PSScriptRoot
$lean = if ($env:LEAN_EXE) {
    $env:LEAN_EXE
} elseif (Test-Path "$env:TEMP\IsingLean480\lean-4.8.0-windows\bin\lean.exe") {
    "$env:TEMP\IsingLean480\lean-4.8.0-windows\bin\lean.exe"
} else {
    (Get-Command lean -ErrorAction Stop).Source
}
$m = if ($env:MATHLIB4_DIR) {
    $env:MATHLIB4_DIR
} else {
    "$env:TEMP\ising-mathlib4-v4.8.0"
}
$logDir = Join-Path $root "logs"
New-Item -ItemType Directory -Force $logDir | Out-Null

$env:LEAN_PATH = @(
    "$m\.lake\build\lib",
    "$m\.lake\packages\aesop\.lake\build\lib",
    "$m\.lake\packages\batteries\.lake\build\lib",
    "$m\.lake\packages\importGraph\.lake\build\lib",
    "$m\.lake\packages\proofwidgets\.lake\build\lib",
    "$m\.lake\packages\Qq\.lake\build\lib",
    "$m\.lake\packages\Cli\.lake\build\lib"
) -join ';'

$files = Get-ChildItem -Path $PSScriptRoot -Recurse -Filter "*.lean" |
    Where-Object { $_.Directory.Name -like $Filter } |
    Sort-Object FullName

$passed = 0
$failed = 0
$sorryFiles = @()

foreach ($f in $files) {
    $id = $f.Directory.Name
    $logFile = Join-Path $logDir "$id.log"
    $sw = [System.Diagnostics.Stopwatch]::StartNew()
    $out = & $lean $f.FullName 2>&1
    $exitCode = $LASTEXITCODE
    $sw.Stop()

    $outText = ($out | Out-String)
    $header = "=== Lean 4.8.0 Audit Log: $id ($($f.Name)) ===`nExitCode: $exitCode`nElapsedMs: $($sw.ElapsedMilliseconds)`n`n"
    [System.IO.File]::WriteAllText($logFile, $header + $outText, [System.Text.UTF8Encoding]::new($false))

    $hasSorryAx = $outText -match 'sorryAx'
    if ($exitCode -eq 0 -and -not $hasSorryAx) {
        $passed++
        Write-Host ("[PASS] {0,-20} ({1,5} ms)" -f $id, $sw.ElapsedMilliseconds) -ForegroundColor Green
    } elseif ($exitCode -eq 0 -and $hasSorryAx) {
        $passed++
        $sorryFiles += $id
        Write-Host ("[PASS+SORRY] {0,-14} ({1,5} ms)" -f $id, $sw.ElapsedMilliseconds) -ForegroundColor Yellow
    } else {
        $failed++
        Write-Host ("[FAIL] {0,-20} ({1,5} ms)" -f $id, $sw.ElapsedMilliseconds) -ForegroundColor Red
        Write-Host $outText
    }
}

Write-Host ""
Write-Host ("Total: {0} | Passed: {1} | Failed: {2} | SorryAx: {3}" -f ($passed + $failed), $passed, $failed, $sorryFiles.Count)
if ($failed -gt 0) { exit 1 } else { exit 0 }
