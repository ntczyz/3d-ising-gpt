# Compile prerequisites before the round-36 certificates. Local Lean/mathlib paths follow Verify34.ps1.
$deps = 'Pair32,Width34,Ports35,Ports35Count,Bands34,LadderBands34,Feedback35,JetGraphs35,JetLabels35,LocalPhysical35'
$modules = 'Jet36,Jet36Source,Jet36Data,Jet36Families,GraphRead36,Jet36Physical,Jet36Mode,Numerator36,GraphCheck36,Level36,Pole36,Vacuum36,Joint36,Joint36Mirror,Joint36Prefix,CrossInv36,Cross36,MainRoot36,MirrorLimit36,LayerLift36,Joint36Height'
& (Join-Path $PSScriptRoot 'Verify34.ps1') -Module "$deps,$modules"


