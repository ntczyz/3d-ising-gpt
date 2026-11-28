import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

namespace CubeBasis
-- spin sites 0,...,7 are labelled by the three binary coordinate bits.
def edges := (List.range 8).bind fun i => ((List.range 3).filter
  (fun j => !(i.testBit j))).map (fun j => 2^i+2^(i+2^j))
def walks : List (Nat × Nat) := edges.foldl (fun l e =>
  l ++ l.map (fun (s,k) => (s ^^^ e,k+1))) [(0,0)]
def table : Array (Array Nat) := Id.run do
  let mut a := Array.mkArray 256 (Array.mkArray 13 0)
  for (s,k) in walks do
    let r := a[s]!
    a := a.set! s (r.set! k (r[k]!+1))
  return a
-- Coefficients after t=x/(1+x), multiplied through by (1+x)^12.
def liftRow (a : Array Nat) := ((List.range 13).map fun j =>
  ((List.range (j+1)).map fun i => a[i]! * Nat.choose (12-i) (j-i)).foldl (·+·) 0).toArray
def coeff (p q : Array Nat) (k : Nat) :=
  ((List.range (k+1)).map fun i => p[i]?.getD 0 * (q[k-i]?.getD 0)).foldl (·+·) 0
def audit : Bool := Id.run do
  let h := table.map liftRow
  for s in [:256] do
    for e in edges do
      for k in [:25] do
        if coeff h[s ^^^ e]! h[0]! k < coeff h[s]! h[e]! k then return false
  return true
theorem cube_source_step_certificate : audit = true := by native_decide
end CubeBasis
