$modules = 'Pair32,Width31,Width34,Bands34,LadderBands34,Feedback35,Feedback35Tangent,Feedback35Top,LowBand35,JetGraphs35,JetLabels35,LocalPhysical35,WidthJet35,Ports35,Ports35Count'
& (Join-Path $PSScriptRoot 'Verify34.ps1') -Module $modules
