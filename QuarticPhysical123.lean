import PairPhysical122
namespace QuarticPhysical123
open PairPhysical122
def fours := pairs.map (fun i => 63 ^^^ i)
def plane (x : Array Nat) := x.map fun i => g[i]!
def covAct (out inp : Array Nat) (v : Array Rat) :=
  out.map fun i => ((Array.range inp.size).map fun j =>
    let l := inp[j]!
    (g[i ^^^ l]!-g[i]!*g[l]!)*v[j]!).foldl (·+·) 0
def dot (u v : Array Rat) := ((Array.range u.size).map fun i => u[i]!*v[i]!).foldl (·+·) 0

def logSeries (f : P) := Id.run do
  let mut out : P := #[0]
  for j in [1:f.size] do
    let corr := ((Array.range (j-1)).map fun k => ((k+1:Nat):Rat)*out[k+1]!*f[j-k-1]!).foldl (·+·) 0
    out := out.push (f[j]!-corr/(j:Rat))
  return out

def checkQuartic := Id.run do
  let one := (Array.range 13).map fun i => if i==0 then (1:Rat) else 0
  let mut v := Array.mkArray 64 one
  let mut logs := #[logSeries one]
  for _ in [:5] do
    let mut a := allX.map fun x => v[x]!.map (p[x]! * ·)
    for j in [:6] do
      let old := a
      a := allX.map fun x =>
        let l := old[x]!
        let r := old[x ^^^ 2^j]!
        (Array.range 13).map fun k =>
          l[k]!+r[k]!+(if k==0 then (0:Rat) else l[k-1]!-r[k-1]!)
    v := a
    logs := logs.push (logSeries ((Array.range 13).map fun k =>
      (allX.map fun x => p[x]!*v[x]![k]!).foldl (·+·) 0))
  let g2 := plane pairs
  let g4 := plane fours
  let mut v2 := g2
  let mut v4 := g4
  let mut corr := Array.mkArray pairs.size (0:Rat)
  let mut coeffs := #[dot g2 g2]
  for n in [1:5] do
    let c := covAct pairs pairs corr
    let b := covAct pairs fours v4
    corr := (Array.range pairs.size).map fun i => c[i]!+b[i]!
    v4 := covAct fours pairs v2
    v2 := covAct pairs pairs v2
    coeffs := coeffs.push (dot g2 v2)
    let pred := dot g4 v4+dot g2 corr-((n+1:Nat):Rat)*coeffs[0]!*coeffs[n]!-
      (((List.range (n-1)).map fun k => coeffs[k+1]!*coeffs[n-k-1]!).foldl (·+·) 0)
    let k := 2*n+4
    if pred != logs[n+1]![k]!+logs[n-1]![k]!-2*logs[n]![k]! then return false
  return true

theorem actual_four_source : checkQuartic=true := by native_decide
#print axioms actual_four_source
end QuarticPhysical123

