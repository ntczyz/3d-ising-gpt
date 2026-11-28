import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open scoped BigOperators
namespace LayerWitness22
-- Flip one spin of the aligned layer: each incident edge changes +1 to -1.
theorem sumFlip {I : Type*} (edges touch : Finset I) [DecidableEq I]
    (sub : touch⊆edges) :
    (∑ _e ∈ edges, (1:ℤ))-(∑ e ∈ edges, (if e∈touch then (-1:ℤ) else 1)) =
    2*(touch.card:ℤ) := by
  rw [← Finset.sum_sub_distrib]
  calc
    (∑ e ∈ edges, ((1:ℤ)-(if e∈touch then (-1:ℤ) else 1))) =
      ∑ e ∈ edges, if e∈touch then (2:ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases h : e∈touch <;> simp [h]
    _ = _ := by simp [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr sub, mul_comm]

-- A matrix commuting with the all-ones matrix must have constant row sums.
theorem rowNecessary {I : Type*} [Fintype I] (M : I→I→ℝ) (i j k : I)
    (comm : ∀ s u, (∑ v,M s v)=(∑ v,M v u)) :
    (∑ v,M i v)=(∑ v,M j v) := (comm i k).trans (comm j k).symm
-- On the eight configurations of three distinguished sites, any two-body
-- log weight (with every other spin fixed) is a sum of three two-variable tables.
noncomputable def third (f : Bool→Bool→Bool→ℝ) : ℝ :=
  f true true true-f true true false-f true false true+f true false false
  -f false true true+f false true false+f false false true-f false false false
theorem directPair (A B C : Bool→Bool→ℝ) :
    third (fun i j k => A i j+B j k+C i k)=0 := by unfold third; ring
noncomputable def sign (a : Bool) : ℝ := if a then 1 else -1
theorem irreducibleTriple (A B C : Bool→Bool→ℝ) (J : ℝ) :
    third (fun i j k => A i j+B j k+C i k+J*sign i*sign j*sign k)=8*J := by
  simp [third,sign]
  ring
end LayerWitness22



