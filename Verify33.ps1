param([string]$Module='Hidden31,Pair32,Width33,Center33,Chains33,HistoryRank33,Predict33,Return33')
$deps=Get-ChildItem "$env:TEMP/ising-mathlib4-v4.8.0/.lake/packages" -Directory | ForEach-Object {Join-Path $_.FullName '.lake/build/lib'}
$dest=New-Item -ItemType Directory -Force "$env:TEMP/ising-round33-olean"
$prior=$env:LEAN_PATH
try {
 $env:LEAN_PATH=(@($dest.FullName,"$env:TEMP/ising-mathlib4-v4.8.0/.lake/build/lib")+$deps) -join [IO.Path]::PathSeparator
 Push-Location $PSScriptRoot
 try {
   foreach ($name in (@($Module.Split(',')) | Select-Object -Unique)) {
     & "$env:TEMP/IsingLean480/lean-4.8.0-windows/bin/lean.exe" -o "$($dest.FullName)/$name.olean" "$name.lean"
     if ($LASTEXITCODE) { throw "$name failed Lean check" }
     Write-Output "$name verified"
   }
 } finally {Pop-Location}
} finally {$env:LEAN_PATH=$prior}









