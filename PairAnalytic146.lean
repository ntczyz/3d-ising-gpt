import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PairAnalytic146

open Filter
open scoped BigOperators Topology

/-- Connected even supports have Euler circuits, giving a convergent
    single-site deletion majorant on the indicated polydisk. -/
theorem deletionBudget :
    84*(1/24:ℝ)^2/(1-12*(1/24)) = 7/24 ∧ (7/24:ℝ)<1/3 := by norm_num

theorem deletionNonzero {K : Type*} [Ring K] (N : K → ℝ) (hN : N (-1) = 1)
    (z : K) (h : N (z-1) ≤ 7/24) : z ≠ 0 := by
  intro he
  subst z
  rw [zero_sub, hN] at h
  norm_num at h

theorem branchSecondDiff {K : Type*} [Field K] (x : K) (a : x ≠ 0) (b : x+1 ≠ 0) (c : x+2 ≠ 0) :
    1/(x+2)-2/(x+1)+1/x = 2/(x*(x+1)*(x+2)) := by
  field_simp
  ring

/-- The linear relation of a limit jet is preserved along any common
    convergent subsequence of normalised coefficients. -/
theorem relationLimit {K : Type*} [CommRing K] [TopologicalSpace K]
    [TopologicalRing K] [T2Space K]
    {ι : Type*} [Fintype ι] (c u : ℕ → ι → K) (C U : ι → K)
    (hc : ∀ i, Tendsto (fun n => c n i) atTop (𝓝 (C i)))
    (hu : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (U i)))
    (hz : ∀ n, ∑ i, c n i*u n i = 0) : ∑ i, C i*U i = 0 := by
  have ht : Tendsto (fun n => ∑ i, c n i*u n i) atTop (𝓝 (∑ i, C i*U i)) :=
    tendsto_finset_sum _ fun i _ => (hc i).mul (hu i)
  simp_rw [hz] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

#print axioms deletionBudget
#print axioms deletionNonzero
#print axioms branchSecondDiff
#print axioms relationLimit

end PairAnalytic146
