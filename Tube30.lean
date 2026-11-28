import RG29Seam
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.List
namespace Tube30
def perm (xs : List Nat) (x : Nat) :=
  (xs.enum.map fun a => if x.testBit a.2 then 2^a.1 else 0).sum
def flipRow := perm [1,0,5,4,3,2]
def flipCol := perm [2,5,0,3,4,1]
def small (x : Nat) := min (min x (63-x)) (min (flipRow x) (63-flipRow x))
def canon (mirror : Bool) (x : Nat) :=
  if mirror then min (small x) (small (flipCol x)) else small x
def states := List.range 64
def reps (b : Bool) := (states.map (canon b)).eraseDups
theorem sizes : (reps false).length=20 ∧ (reps true).length=14 := by native_decide
def signature (b : Bool) (y : Nat) := states.map fun x => (canon b x,RG29Seam.mismatches x y)
def orderKey (a b : Nat × Nat) := a.1*14+a.2 ≤ b.1*14+b.2
instance (a b : Nat × Nat) : Decidable (orderKey a b) := Nat.decLe _ _
theorem tables : ∀ (b : Bool) (y : Fin 64),
    List.mergeSort orderKey (signature b y.val) =
    List.mergeSort orderKey (signature b (canon b y.val)) := by native_decide
def weight (q : ℝ) (v : Nat → ℝ) (a : Nat × Nat) := v a.1*q^a.2
def full (q : ℝ) (v : Nat → ℝ) (y : Nat) :=
  (states.map fun x => v x*q^(RG29Seam.mismatches x y)).sum
def reduced (b : Bool) (q : ℝ) (v : Nat → ℝ) (y : Nat) :=
  ((signature b (canon b y)).map (weight q v)).sum
theorem intertwine (b : Bool) (q : ℝ) (v : Nat → ℝ) (y : Fin 64) :
    full q (fun x => v (canon b x)) y = reduced b q v y := by
  have h := (List.perm_mergeSort orderKey (signature b y)).symm
  rw [tables b y] at h
  have e := ((h.trans (List.perm_mergeSort orderKey _)).map (weight q v)).sum_eq
  simpa only [signature,List.map_map,Function.comp_def,weight] using e
theorem canon_idem : ∀ (b : Bool) (y : Fin 64), canon b (canon b y)=canon b y := by native_decide
theorem all_layers (b : Bool) (q : ℝ) (v : Nat → ℝ) (n : Nat) (y : Fin 64) :
    ((full q)^[n] (fun x => v (canon b x))) y =
    ((reduced b q)^[n] v) (canon b y) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have eq : full q ((full q)^[n] (fun x => v (canon b x))) y =
        full q (fun x => ((reduced b q)^[n] v) (canon b x)) y := by
      unfold full
      congr 1
      apply List.map_congr
      intro x hx
      have hx' := List.mem_range.mp hx
      exact congrArg (fun a : ℝ => a*q^(RG29Seam.mismatches x y)) (ih ⟨x,hx'⟩)
    rw [eq,intertwine]
    unfold reduced
    rw [canon_idem b y]
end Tube30



