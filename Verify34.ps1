param([string[]]$Module='Hidden31,Pair32,Width31,Width34,Width34Hankel,Width34Galois,Return34,Return34Family,Return34Rank,Return34Diagonal,Bands34,BandLimit34,LadderBands34')
$deps=Get-ChildItem "$env:TEMP/ising-mathlib4-v4.8.0/.lake/packages" -Directory | ForEach-Object {Join-Path $_.FullName '.lake/build/lib'}
$dest=New-Item -ItemType Directory -Force "$env:TEMP/ising-round34-olean"
$prior=$env:LEAN_PATH
try {
 $env:LEAN_PATH=(@($dest.FullName,"$env:TEMP/ising-mathlib4-v4.8.0/.lake/build/lib")+$deps) -join [IO.Path]::PathSeparator
 Push-Location $PSScriptRoot
 try {
   foreach ($name in (@($Module -split ',') | Select-Object -Unique)) {
     $firstDiagnostic = $null
     $lastOutput = $null
     & "$env:TEMP/IsingLean480/lean-4.8.0-windows/bin/lean.exe" -o "$($dest.FullName)/$name.olean" "$name.lean" 2>&1 |
       ForEach-Object {
         $line = $_.ToString()
         if ($line.Trim()) { $lastOutput = $line }
         if (!$firstDiagnostic -and $line -match '\.lean:\d+:\d+: error:') { $firstDiagnostic = $line }
         Write-Output $line
       }
     $leanExit = $LASTEXITCODE
     if ($leanExit) {
       if (!$firstDiagnostic) { $firstDiagnostic = $lastOutput }
       throw "Lean exit $leanExit ($name). $firstDiagnostic"
     }
     Write-Output "$name verified"
   }
 } finally {Pop-Location}
} finally {$env:LEAN_PATH=$prior}
