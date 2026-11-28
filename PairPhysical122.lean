import Mathlib.Data.Rat.Lemmas
namespace PairPhysical122
abbrev P := Array Rat
def allX := Array.range 64
def bits (x s : Nat) : Rat := ((Array.range 6).map fun k =>
  if x.testBit k && s.testBit k then (-1:Rat) else 1).foldl (·*·) 1
def weight (x : Nat) : Rat := Id.run do
  let mut a : Rat := 1
  for k in [:6] do
    if k<3 then a := a*(if x.testBit k == x.testBit (k+3) then 61 else 39)
    if k%3<2 then a := a*(if x.testBit k == x.testBit (k+1) then 61 else 39)
  return a
def z := (allX.map weight).foldl (·+·) 0
def p := allX.map (fun x => weight x/z)
def g := allX.map fun s => (allX.map fun x => p[x]!*bits x s).foldl (·+·) 0
def pairs := ((List.range 6).bind fun i => (List.range i).map fun j => 2^i+2^j).toArray
def propagate (v : Array P) := Id.run do
  let mut a := allX.map fun x => v[x]!.map (p[x]! * ·)
  for j in [:6] do
    let old := a
    a := allX.map fun x =>
      let l := old[x]!
      let r := old[x ^^^ 2^j]!
      (Array.range 11).map fun k =>
        l[k]!+r[k]!+(if k==0 then (0:Rat) else l[k-1]!-r[k-1]!)
  return a

def check := Id.run do
  let one := (Array.range 11).map fun i => if i==0 then (1:Rat) else 0
  let mut v := Array.mkArray 64 one
  let mut norms := #[one]
  for _ in [:5] do
    v := propagate v
    norms := norms.push ((Array.range 11).map fun k =>
      (allX.map fun x => p[x]!*v[x]![k]!).foldl (·+·) 0)
  let mut y := pairs.map fun s => g[s]!
  for n in [1:5] do
    let old := y
    y := pairs.map fun s => ((Array.range pairs.size).map fun j =>
      let t := pairs[j]!
      (g[s ^^^ t]!-g[s]!*g[t]!)*old[j]!).foldl (·+·) 0
    let c := ((Array.range pairs.size).map fun j => g[pairs[j]!]!*y[j]!).foldl (·+·) 0
    for k in [:2*n+3] do
      let d := ((Array.range (k+1)).map fun i =>
        norms[n+1]![i]!*norms[n-1]![k-i]!-norms[n]![i]!*norms[n]![k-i]!).foldl (·+·) 0
      if d != (if k==2*n+2 then c else 0) then return false
  return true

theorem first_survivor : check=true := by native_decide
#print axioms first_survivor
end PairPhysical122
