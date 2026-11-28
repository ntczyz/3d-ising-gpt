import Mathlib.Data.Rat.Lemmas
namespace PairPlane120
-- An asymmetric set of pinned readouts is unnecessary: Walsh extraction
-- averages over all configurations. Horizontal single-bond weights are 61,39.
def chi (x s : Nat) : Rat :=
  ((Array.range 6).map fun j => if x.testBit j && s.testBit j then (-1:Rat) else 1).foldl (·*·) 1
def horizontal (x : Nat) : Rat := Id.run do
  let mut d : Rat := 1
  for i in [:6] do
    if i%3<2 then d := d*(if x.testBit i == x.testBit (i+1) then 61 else 39)
    if i<3 then d := d*(if x.testBit i == x.testBit (i+3) then 61 else 39)
  return d
def volume := Array.range 64
def Z := (volume.map horizontal).foldl (·+·) 0
def gs := volume.map fun s => (volume.map (fun x => horizontal x*chi x s)).foldl (·+·) 0 /Z
def pairs := ((List.range 6).bind fun i => (List.range i).map fun j => 2^i+2^j).toArray
def B := (pairs.map fun q => gs[q]!*(gs[33 ^^^ q]!-gs[33]!*gs[q]!)).foldl (·+·) 0 -
    (((Array.range 4).map fun k => gs[1+2^(k+1)]!*gs[32+2^(k+1)]!).foldl (·+·) 0)

abbrev Poly := Array Rat
def pass (v : Array Poly) : Array Poly := Id.run do
  let mut u := volume.map fun y => v[y]!.map (horizontal y * ·)
  for i in [:6] do
    let old := u
    u := volume.map fun x =>
      let l := old[x]!
      let r := old[x ^^^ (2^i)]!
      (Array.range 5).map fun k => (l[k]!+r[k]! +
        (if k==0 then (0:Rat) else l[k-1]!-r[k-1]!))/2
  return u.map fun row => row.map (fun t => t*64/Z)

def mixed (v : Array Poly) : Rat :=
  (volume.map fun x => chi x 33*(v[x]![4]!-v[x]![2]!^2/2)).foldl (·+·) 0/64

def result := Id.run do
  let one := Array.mkArray 64 (#[1,0,0,0,0]:Poly)
  let v := pass (pass one)
  let w := pass v
  return mixed v == B && mixed w == B

theorem physical_quartic : result = true := by native_decide
#print axioms physical_quartic
end PairPlane120

