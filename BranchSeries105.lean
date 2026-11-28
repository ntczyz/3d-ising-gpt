import LocalKernel105
namespace BranchSeries105
open BigOperators Filter
open scoped Topology ENNReal
noncomputable section
variable {S I : Type*}
structure System (S I : Type*) where
  branches : S → Finset I
  child : S → I → S
  weight : S → I → ℝ
  base : S → ℝ
  bounded : ∀ s,|base s|≤1
  budget : ∀ s,∑ i∈branches s,|weight s i|≤1

namespace System
variable (g : System S I)
def step (f : S → ℝ) (s : S) := ∑ i∈g.branches s,g.weight s i*f (g.child s i)
theorem bound {f : S → ℝ} {c : ℝ} (hc : 0≤c) (h : ∀ s,|f s|≤c) (s : S) : |g.step f s|≤c := by
  calc
    _ ≤ ∑ i∈g.branches s,|g.weight s i*f (g.child s i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i∈g.branches s,|g.weight s i| *c := Finset.sum_le_sum (fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _))
    _ = (∑ i∈g.branches s,|g.weight s i|)*c := (Finset.sum_mul ..).symm
    _ ≤ c := by simpa using (mul_le_mul_of_nonneg_right (g.budget s) hc)

def iter (f : S → ℝ) : ℕ → S → ℝ
  | 0 => f
  | n+1 => g.step (iter f n)
def a (s : S) (n : ℕ) := g.iter g.base n s
theorem iterBound (f : S → ℝ) (h : ∀ s,|f s|≤1) (n : ℕ) (s : S) : |g.iter f n s|≤1 := by
  induction n generalizing s with
  | zero => exact h _
  | succ n ih => exact g.bound zero_le_one ih s

def series (s : S) : FormalMultilinearSeries ℝ ℝ ℝ := fun n =>
  g.a s n • ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ
theorem rad (s : S) : (1:ℝ≥0∞) ≤ (g.series s).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound (C:=1)
  intro n
  simp only [series,NNReal.coe_one,one_pow,mul_one]
  rw [norm_smul (g.a s n) (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ),ContinuousMultilinearMap.norm_mkPiAlgebraFin (Ei:=fun _ => ℝ),mul_one]
  exact g.iterBound _ g.bounded _ _
theorem analytic (s : S) (z : ℝ) (hz : |z|<1) : AnalyticAt ℝ (g.series s).sum z := by
  have pos := lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞)<1) (g.rad s)
  apply ((g.series s).hasFPowerSeriesOnBall pos).analyticAt_of_mem
  apply lt_of_lt_of_le _ (g.rad s)
  simpa [Metric.emetric_ball,edist_dist,Real.dist_eq] using (ENNReal.ofReal_lt_one.mpr hz)

theorem trunc (z : ℝ) (f : S → ℝ) (rec : ∀ s,f s=g.base s+z*g.step f s) (n : ℕ) (s : S) :
    f s=(∑ j∈Finset.range n,g.a s j*z^j)+z^n*g.iter f n s := by
  have one (k : ℕ) (t : S) : g.iter f k t=g.a t k+z*g.iter f (k+1) t := by
    induction k generalizing t with
    | zero => simpa [a,iter] using rec t
    | succ k ih =>
      change (∑ i∈g.branches t,g.weight t i*g.iter f k (g.child t i))=(_+_)
      simp_rw [ih]
      simp only [a,iter,step,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      apply congrArg₂ (·+·) rfl
      apply Finset.sum_congr rfl
      intro i _; apply Finset.sum_congr rfl; intro j _; ring
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    calc
      _ = _ := ih
      _ = _ := by rw [one n s,Finset.sum_range_succ,pow_succ]; ring

theorem identifies (f : S → ℝ) (z : ℝ) (hz : |z|<1) (boundF : ∀ s,|f s|≤1)
    (rec : ∀ s,f s=g.base s+z*g.step f s) (s : S) : f s=(g.series s).sum z := by
  have sz : Summable (fun j => g.a s j*z^j) := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (summable_geometric_of_lt_one (abs_nonneg z) hz)
    intro j
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    exact mul_le_of_le_one_left (by positivity) (g.iterBound _ g.bounded _ _)
  have rem : Tendsto (fun n => z^n*g.iter f n s) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg z) hz)
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    exact mul_le_of_le_one_right (by positivity) (g.iterBound _ boundF _ _)
  have lim := sz.hasSum.tendsto_sum_nat.add rem
  have cc : Tendsto (fun _ : ℕ => f s) atTop (𝓝 (∑' j,g.a s j*z^j)) := by
    simpa only [add_zero,←g.trunc z f rec] using lim
  have val := tendsto_nhds_unique tendsto_const_nhds cc
  convert val using 1
  unfold FormalMultilinearSeries.sum; apply tsum_congr
  intro j; simp [series,ContinuousMultilinearMap.mkPiAlgebraFin_apply]
end System
end
end BranchSeries105
#print axioms BranchSeries105.System.identifies

