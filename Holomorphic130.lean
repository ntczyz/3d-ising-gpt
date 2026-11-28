import LimitWall130
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Basic

namespace Holomorphic130
open scoped BigOperators NNReal ENNReal
noncomputable section

-- A scalar monomial is the diagonal of this continuous n-linear map.
def multilinear (a : Nat → ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (a n)

theorem sum_eq (a : Nat → ℂ) :
    (multilinear a).sum = fun z : ℂ => ∑' n,a n*z^n := by
  funext z
  simp [FormalMultilinearSeries.sum,multilinear,mul_comm]

theorem radius_bound (a : Nat → ℂ) (r : ℝ≥0) (b : ℝ)
    (budget : LimitWall130.Budget a r b) : (r : ℝ≥0∞)≤(multilinear a).radius := by
  apply (multilinear a).le_radius_of_summable
  simp only [multilinear,ContinuousMultilinearMap.norm_mkPiRing]
  exact summable_of_sum_range_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg r.property n)) budget

theorem analytic (a : Nat → ℂ) {r b : ℝ} (budget : LimitWall130.Budget a r b)
    (z : ℂ) (hz : ‖z‖<r) : AnalyticAt ℂ (fun w : ℂ => ∑' n,a n*w^n) z := by
  let ρ : ℝ≥0 := ⟨r,(norm_nonneg z).trans hz.le⟩
  have rad := radius_bound a ρ b budget
  have mem : edist z 0<(ρ : ℝ≥0∞) := by
    rw [edist_lt_coe]
    change dist z 0 < r
    simpa only [dist_zero_right] using hz
  have pos : 0<(multilinear a).radius := lt_of_le_of_lt zero_le' (mem.trans_le rad)
  rw [←sum_eq]
  exact ((multilinear a).hasFPowerSeriesOnBall pos).analyticAt_of_mem (mem.trans_le rad)

theorem holomorphic (a : Nat → ℂ) {r b : ℝ} (budget : LimitWall130.Budget a r b) :
    DifferentiableOn ℂ (fun w : ℂ => ∑' n,a n*w^n) {z | ‖z‖<r} :=
  fun z hz => (analytic a budget z hz).differentiableAt.differentiableWithinAt

end
end Holomorphic130
