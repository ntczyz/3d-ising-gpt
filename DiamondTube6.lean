import Mathlib.Tactic.Ring

namespace DiamondTube6
def a : Nat := 155785403
def b : Nat := 100000000
def edges : List (Nat × Nat) :=
  [(0,2),(0,3),(1,3),(1,2),(2,5),(2,4),(3,4),(3,5),
   (4,6),(4,7),(5,7),(5,6),(6,1),(6,0),(7,0),(7,1)]
def weights : Array Nat := ((List.range 256).map fun x =>
  let s := (edges.filter (fun p => x.testBit p.1 == x.testBit p.2)).length
  a^s*b^(16-s)).toArray
def act (v : Array Nat) : Array Nat := Id.run do
  let mut u := v
  for j in [:8] do
    let old := u
    u := ((List.range 256).map fun i => a*old[i]!+b*old[i ^^^ (2^j)]!).toArray
  return u.zipWith weights (·*·)
def trial : Nat → Array Nat
  | 0 => Array.mkArray 256 1
  | n+1 =>
    let u := act (trial n)
    let d := u.foldl max 1
    u.map (fun s => 1+(s*10^15)/d)
def check : Bool :=
  let v := trial 40
  let u := act v
  (List.range 256).all fun i => v[i]!>0 &&
      1000*u[i]! ≤ 571337*(a*b)^12*v[i]!
theorem eight_site_upper : check = true := by native_decide
end DiamondTube6
