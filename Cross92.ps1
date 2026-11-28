param([string]$SavePath)
$ErrorActionPreference='Stop'
Add-Type -Path (Join-Path $PSScriptRoot Shell89.cs)
$microscopic=[Shell89]::new(17)
$known=@{}
if ([IO.File]::Exists($SavePath)) {
    foreach ($line in [IO.File]::ReadLines($SavePath)) {
        if ($line -notmatch '^(\d+,\d+,\d+,\d+),-?\d+$') {
            throw "Incomplete input row in $SavePath"
        }
        $known[$Matches[1]]=$true
    }
}
$writer=[IO.File]::AppendText($SavePath)
try {
    foreach($shape in @(@(1,1,1,11), @(2,1,1,14), @(2,2,1,17))) {
        $order=$shape[3]
        for ($x=0;$x -le $order;$x++) {
            for ($y=0;$y -le $x;$y++) {
                for ($z=0;$z -le $y;$z++) {
                    $length=$x+$y+$z
                    $toTarget=[Math]::Abs($x-$shape[0])+[Math]::Abs($y-$shape[1])+[Math]::Abs($z-$shape[2])
                    for($n=$length;$n -le $order-$toTarget;$n+=2) {
                        $key="$x,$y,$z,$n"
                        if (!$known.ContainsKey($key)) {
                            $v=$microscopic.At($x,$y,$z,$n)
                            $writer.WriteLine("$key,$v")
                            $known[$key]=$true
                        }
                    }
                }
            }
            $writer.Flush()
        }
        $writer.Flush()
        Write-Output "Complete order $order for ($($shape[0]),$($shape[1]),$($shape[2]))"
    }
} finally { $writer.Dispose() }
