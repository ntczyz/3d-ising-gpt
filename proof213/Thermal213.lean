import Marked213
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Sparse213
open Finset Real
variable {V : Type} [Fintype V] (s : Fin 3 → V ≃ V)

/-- The unlogged two-site local measurement on a diagonal with entries
    2^j is the sum of exp(-λ log(2) j). Normalization uses natural logs. -/
theorem valuation (D : V → Bool) (N : ℕ) (K : ℝ) :
    exp (-(4*K/log 2)*(log 2 * (mark N s D:ℝ))) =
        exp (-4*K*(3*(N:ℝ)+1)) ^ active D * exp (-4*K)^total s D := by
  have hn : log 2 ≠ 0 := ne_of_gt (log_pos (by norm_num : (1:ℝ) < 2))
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add,mark]
  congr 1
  push_cast
  field_simp
  ring

theorem model (K : ℝ) (U : Finset (V → Bool)) :
    (∑ D ∈ U, exp (K*(spinEnergy s D:ℝ))) =
      exp (3*K*(Fintype.card V:ℝ)) * ∑ D ∈ U, exp (-4*K)^total s D := by
  rw [mul_sum]
  apply sum_congr rfl
  intro D _
  rw [energy, ← exp_nat_mul, ← exp_add]
  congr 1
  push_cast
  ring

theorem dyadic_sum {A : Type} (U : Finset A) (m : A → ℕ) (K : ℝ) :
    (∑ x ∈ U, exp (-4*K*(m x:ℝ))) = ∑ i ∈ U.image m, (counts U m i:ℝ)* exp (-4*K*i) := by
  have h : ∀ x ∈ U, m x ∈ U.image m := fun _ ht => mem_image_of_mem _ ht
  rw [← sum_fiberwise_of_maps_to' h (fun i => exp (-4*K*(i:ℝ)))]
  simp [counts]

#print axioms valuation
#print axioms model
#print axioms dyadic_sum
end Sparse213
