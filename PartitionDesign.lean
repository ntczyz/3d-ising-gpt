import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

namespace PartitionDesign
def chosen (x y z : ℤ) : Bool := decide (x%2=y%2 ∧ y%2=z%2)
def aroundX (x y z : ℤ) :=
  [chosen x y z,chosen x (y-1) z,chosen x y (z-1),chosen x (y-1) (z-1)]
theorem geometry (x y z : ℤ) :
    (aroundX x y z).count true=1 ∧ (aroundX y z x).count true=1 ∧
    (aroundX z x y).count true=1 ∧
    ((aroundX x y z)++(aroundX (x-1) y z)).count true=2 := by
  by_cases hx : x%2=0 <;> by_cases hy : y%2=0 <;> by_cases hz : z%2=0 <;>
    simp (disch := omega) only [aroundX,chosen,decide_eq_true,decide_eq_false] <;> decide

-- Corner numbers use three binary coordinate bits.
def bonds : List (Nat × Nat) :=
  (List.range 8).bind fun v => ((List.range 3).filter fun j => !(v.testBit j)).map
    fun j => (v,v+2^j)
def walks : List (Nat × Nat) := bonds.foldl (fun l e =>
  l ++ l.map (fun (m,k) => (m ^^^ (2^e.1+2^e.2),k+1))) [(0,0)]
def row (s : Nat) := (List.range 13).map fun k => walks.count (s,k)
theorem enumeration : bonds.length=12 ∧ walks.length=4096 ∧
    row 0 = [1,0,0,0,6,0,16,0,9,0,0,0,0] ∧
    ((walks.map Prod.fst).eraseDups.length=128) := by native_decide
end PartitionDesign
