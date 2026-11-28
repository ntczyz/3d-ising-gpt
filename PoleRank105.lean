import PoleMinor105
import Mathlib.Analysis.Analytic.IsolatedZeros
namespace PoleRank105
open Matrix Filter Finset
open scoped Topology BigOperators
noncomputable section
variable {m : ℕ}
theorem entire (A : ℂ → M m) (hA : ∀ z i j,AnalyticAt ℂ (fun w => A w i j) z) :
    AnalyticOn ℂ (fun z => (cleared (A z)).det) Set.univ := by
  intro z _
  simp only [Matrix.det_apply,cleared,smul_eq_mul]
  apply Finset.analyticAt_sum
  intro p _
  simp only [Units.smul_def,zsmul_eq_mul]
  apply AnalyticAt.mul analyticAt_const
  apply Finset.analyticAt_prod
  intro i _
  apply Finset.analyticAt_prod
  intro j _
  exact hA _ _ _

theorem witness (A : ℂ → M m) (hA : ∀ z i j,AnalyticAt ℂ (fun w => A w i j) z)
    (pole x : ℂ) (D : Set ℂ) (hits : ∃ᶠ z in 𝓝[≠] x,z∈D)
    (diag : ∀ i,A pole i i=0) (off : ∀ i j,i≠j → A pole i j≠0)
    (nz : ∀ z∈D,∀ i j,A z i j≠0) :
    ∃ z∈D, (reciprocal (A z)).det≠0 := by
  by_contra! bad
  have eqn : ∃ᶠ z in 𝓝[≠] x,(cleared (A z)).det=(fun _ : ℂ => (0:ℂ)) z := by
    apply hits.mono
    intro z hz
    rw [clear_scale _ (nz z hz),det_mul,bad z hz,mul_zero]
  have eqf := (entire A hA).eq_of_frequently_eq (fun _ _ => analyticAt_const) eqn
  exact diagonal_test _ diag off (congrFun eqf pole)
end
end PoleRank105
#print axioms PoleRank105.witness

