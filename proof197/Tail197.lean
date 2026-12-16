import Jump197
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
namespace Tail197
open Finset Filter
open scoped Topology BigOperators
noncomputable section

/-- For a tail indexed from zero put g = integrated nonnegative response.
The analytic step supplies the finite bounds, with b+g the residual. -/
theorem absolute (b g : ℕ → ℝ) (E D : ℝ) (p : ∀ k,0≤g k)
    (err : ∀ m,(∑ k ∈ range m,|b k+g k|)≤E)
    (mass : ∀ m,(∑ k ∈ range m,g k)≤D) :
    Summable (fun k => |b k|) ∧ (∑' k, |b k|) ≤ E+D ∧
    Summable (fun k => max (b k) 0) ∧ (∑' k, max (b k) 0)≤E := by
  have all (m : ℕ) : (∑ k ∈ range m,|b k|) ≤ E+D := by
    apply le_trans _ (add_le_add (err m) (mass m))
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro k _
    have h := abs_sub (b k+g k) (g k)
    rwa [add_sub_cancel_right,abs_of_nonneg (p k)] at h
  have up (m : ℕ) : (∑ k ∈ range m,max (b k) 0)≤E := by
    apply le_trans _ (err m)
    apply sum_le_sum
    exact fun k _ => max_le ((le_add_of_nonneg_right (p k)).trans
      (le_abs_self _)) (abs_nonneg _)
  have s₁ := summable_of_sum_range_le (f:=fun i => |b i|) (fun i => abs_nonneg _) all
  have s₂ := summable_of_sum_range_le (f:=fun i => max (b i) 0) (fun i => le_max_right _ _) up
  exact ⟨s₁,le_of_tendsto' s₁.hasSum.tendsto_sum_nat all,
         s₂,le_of_tendsto' s₂.hasSum.tendsto_sum_nat up⟩

theorem upper (b g : ℕ → ℝ) (E X S : ℝ) (p : ∀ k,0≤g k)
    (err : ∀ m,(∑ k ∈ range m,|b k+g k|)≤E)
    (lim : Tendsto (fun m => S+∑ k ∈ range m,b k) atTop (𝓝 X)) :
    X≤S+E := by
  apply le_of_tendsto' lim
  intro m
  apply add_le_add_left
  exact (sum_le_sum fun k _ => (le_add_of_nonneg_right (p k)).trans (le_abs_self (b k+g k))).trans
    (err m)

#print axioms absolute
#print axioms upper
end
end Tail197
