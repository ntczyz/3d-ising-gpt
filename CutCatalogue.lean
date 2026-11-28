import Mathlib.Tactic.Ring

namespace CutCatalogue
-- A signed permutation can sort the three absolute values descending.
theorem normal_types (a b c : ℤ) (ha : a≤1) (hp : 0<a)
    (hab : b≤a) (hbc : c≤b) (hc : 0≤c) :
    (a,b,c)=(1,0,0) ∨ (a,b,c)=(1,1,0) ∨ (a,b,c)=(1,1,1) := by
  simp only [Prod.mk.injEq]
  omega

def cost (k : Nat) (x y : Int) : Nat :=
  if k=1 then x.natAbs+y.natAbs else
  if k=2 then 2*x.natAbs+y.natAbs else x.natAbs+y.natAbs+(x+y).natAbs
theorem coord_bound (k : Nat) (x y : Int) :
    x.natAbs≤cost k x y ∧ y.natAbs≤cost k x y := by
  unfold cost; split <;> (try split) <;> omega

abbrev H := Nat × Nat × Nat
def forms := (List.range 16).bind fun i =>
  let a := i+1
  if 16%a=0 then (List.range a).map (fun b => (a,b,16/a)) else []
def member (h : H) (x y : Int) : Bool :=
  decide (y%(h.2.2:Int)=0 ∧ (x-(h.2.1:Int)*(y/(h.2.2:Int)))%(h.1:Int)=0)
def ints := (List.range 17).map fun i : Nat => (i:Int)-8
def short (k : Nat) (h : H) :=
  (ints.bind (fun x => ints.filterMap (fun y =>
    if (x != 0 || y != 0) && member h x y then some (cost k x y) else none))).foldl min 99
def best (k : Nat) := (forms.map (short k)).foldl max 0
theorem finite_distances : forms.length=31 ∧ best 1=5 ∧ best 2=8 ∧ best 3=8 := by native_decide
end CutCatalogue
