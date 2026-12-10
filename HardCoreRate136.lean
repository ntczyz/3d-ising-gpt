import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace HardCoreRate136
open scoped BigOperators

theorem eigenvector_test {I : Type*} [Fintype I] (v ψ : I → ℝ) (c ρ : ℝ) (n : ℕ)
    (test : ∑ i, v i*ψ i = ρ^n*c) :
    (ρ^n*c)^2 ≤ (∑ i, (v i)^2)*(∑ i, (ψ i)^2) := by
  simpa only [test] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v ψ

theorem dirichlet_line (x t : ℝ) :
    Real.sin (x-t) + Real.sin (x+t) = 2*Real.cos t*Real.sin x := by
  rw [Real.sin_sub,Real.sin_add]
  ring

theorem independent_boxes (x y ev μ h v : ℝ) (n : ℕ) (single : ev=2*(h+v)*μ)
    (eachStep : x = (n:ℝ)*ev*y) : x = 2*(n:ℝ)*(h+v)*μ*y := by
  rw [eachStep,single]
  ring

theorem quarter_rate (r : ℝ) (hr : r ≠ 0) : (4*r)^2/(8*r)^2 = 1/4 := by
  field_simp
  ring

/-- Exponential tilting at finite length; neither independence nor an
asymptotic exchange of limits is assumed. -/
theorem tilted_sum {I : Type*} (S : Finset I) (A : Finset I) (hA : A ⊆ S)
    (weight tilt : I → ℝ) (w : ∀ i ∈ S, 0 ≤ weight i) (t : ∀ i ∈ S, 0 ≤ tilt i)
    (R : ℝ) (bound : ∀ i ∈ A, R ≤ tilt i) :
    R * (∑ i ∈ A, weight i) ≤ ∑ i ∈ S, tilt i * weight i := by
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (bound i hi)
    (w i (hA hi)))).trans (Finset.sum_le_sum_of_subset_of_nonneg hA
      (fun i hi _ => mul_nonneg (t i hi) (w i hi)))

#print axioms eigenvector_test
#print axioms dirichlet_line
#print axioms quarter_rate
#print axioms tilted_sum
end HardCoreRate136
