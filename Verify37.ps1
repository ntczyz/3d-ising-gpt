# The prerequisites use the same pinned local Lean/mathlib as Verify34.ps1.
$deps = 'Pair32,Width34,Ports35,Ports35Count,Joint36,Joint36Mirror,Joint36Height,Bands34,LadderBands34,Feedback35,Jet36,Jet36Data,Numerator36,GraphRead36,Level36,JetGraphs35,JetLabels35,LocalPhysical35'
$modules = 'Coefficients37,Physical37,Factor37,Split37,Jet37,Jet37Source,Jet37Data,Jet37Families,Jet37Budget,Newton37,Old37Data,Old37,Hankel37,Mirror37,Mirror37Reach,Mirror37States,Mirror37Bounds,MirrorTrial37,PlanarTrial37,PositiveResidual37,ActualResidual37'
& (Join-Path $PSScriptRoot 'Verify34.ps1') -Module "$deps,$modules"

