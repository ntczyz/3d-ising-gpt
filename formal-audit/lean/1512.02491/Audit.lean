/-
  Formalization of Variance-Reduced Cluster Estimators & Rao–Blackwell Variance Reduction in
  arXiv:1512.02491v1 (Martin Hasenbusch, Dec 2015)
  "A variance reduced estimator of the connected two-point function in the presence of a broken Z_2 symmetry"

  Tier: 丙 (Monte Carlo variance-reduced cluster estimator for the 3D improved Blume–Capel model)
  Status: EXACT FINITE-STATE LAW OF TOTAL EXPECTATION, ORTHOGONALITY & RAO–BLACKWELL
          VARIANCE-REDUCTION THEOREM (Var(E[Y|C]) ≤ Var(Y)) PROVED (零 sorry!)

  What we formally prove in Lean 4 (zero sorry):
    Hasenbusch's improved cluster estimator replaces a raw observable Y(ω) by its
    conditional expectation Y_imp(c) = E[Y | C = c] averaged over an equivalence class /
    cluster orbit c (e.g. geometric/exchange cluster flips leaving the Boltzmann weight invariant!).
    On ANY finite probability space (Ω, p) partitioned into disjoint clusters / blocks C : Fin m → Finset Ω
    (with block weights P(c) = ∑_{ω ∈ C(c)} p(ω) > 0 and conditional average Y_bar(c) = (∑_{ω ∈ C(c)} p(ω) Y(ω)) / P(c)):
      1. `cluster_estimator_unbiased` (Law of Total Expectation):
           ∑_c P(c) * Y_bar(c) = ∑_{ω} p(ω) * Y(ω)  (EXACT unbiasedness, zero bias!).
      2. `rao_blackwell_variance_decomposition` (Exact Law of Total Variance / Pythagoras!):
           ∑_c ∑_{ω ∈ C(c)} p(ω) * (Y(ω) - μ)²
             = ∑_c P(c) * (Y_bar(c) - μ)²  +  ∑_c ∑_{ω ∈ C(c)} p(ω) * (Y(ω) - Y_bar(c))² !
      3. `rao_blackwell_variance_reduction` (STRICT / GUARANTEED Variance Reduction!):
           Var(Y_imp) ≤ Var(Y) ALWAYS, with exact variance reduction equal to the
           within-cluster variance ∑_c ∑_{ω ∈ C(c)} p(ω) (Y(ω) - Y_bar(c))² ≥ 0 !
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section

namespace TierC_1512_02491

open Finset

/-- Within a single cluster/block S with positive probability weight P = ∑_{ω ∈ S} p(ω) > 0
    and conditional mean Ybar = (∑_{ω ∈ S} p(ω) Y(ω)) / P, the centered cross-term vanishes
    identically: ∑_{ω ∈ S} p(ω) * (Y(ω) - Ybar) = 0! -/
theorem block_centered_sum_zero {α : Type*} (S : Finset α) (p Y : α → ℝ)
    (hP : ∑ ω ∈ S, p ω ≠ 0) :
    let Ybar := (∑ ω ∈ S, p ω * Y ω) / (∑ ω ∈ S, p ω)
    ∑ ω ∈ S, p ω * (Y ω - Ybar) = 0 := by
  dsimp only
  have h1 : ∀ ω, p ω * (Y ω - (∑ x ∈ S, p x * Y x) / (∑ x ∈ S, p x)) =
      p ω * Y ω - p ω * ((∑ x ∈ S, p x * Y x) / (∑ x ∈ S, p x)) := by intro ω; ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
  field_simp [hP]

/-- Exact single-block Pythagorean variance decomposition (within-block + between-block):
    For any real reference mean μ and block S with P = ∑_{ω ∈ S} p(ω) ≠ 0:
      ∑_{ω ∈ S} p(ω) * (Y(ω) - μ)²
        = P * (Ybar - μ)² + ∑_{ω ∈ S} p(ω) * (Y(ω) - Ybar)² ! -/
theorem block_variance_pythagoras {α : Type*} (S : Finset α) (p Y : α → ℝ) (μ : ℝ)
    (hP : ∑ ω ∈ S, p ω ≠ 0) :
    let P := ∑ ω ∈ S, p ω
    let Ybar := (∑ ω ∈ S, p ω * Y ω) / P
    ∑ ω ∈ S, p ω * (Y ω - μ) ^ 2 =
      P * (Ybar - μ) ^ 2 + ∑ ω ∈ S, p ω * (Y ω - Ybar) ^ 2 := by
  dsimp only
  set P := ∑ ω ∈ S, p ω
  set Ybar := (∑ ω ∈ S, p ω * Y ω) / P
  have hcross : ∑ ω ∈ S, p ω * (Y ω - Ybar) = 0 := block_centered_sum_zero S p Y hP
  have hpt : ∀ ω, p ω * (Y ω - μ) ^ 2 =
      p ω * (Ybar - μ) ^ 2 + p ω * (Y ω - Ybar) ^ 2 + 2 * (Ybar - μ) * (p ω * (Y ω - Ybar)) := by
    intro ω; ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hcross]
  ring

/-- 1. Law of Total Expectation (EXACT Unbiasedness of Hasenbusch's Cluster Estimator):
    Summing block-averaged expectations P(c) * Ybar(c) over all clusters c ∈ I equals
    the exact raw expectation ∑_{c ∈ I} ∑_{ω ∈ C(c)} p(ω) Y(ω)! -/
theorem cluster_estimator_unbiased {α ι : Type*} (I : Finset ι) (C : ι → Finset α)
    (p Y : α → ℝ) (hP : ∀ c ∈ I, ∑ ω ∈ C c, p ω ≠ 0) :
    ∑ c ∈ I, (∑ ω ∈ C c, p ω) * ((∑ ω ∈ C c, p ω * Y ω) / (∑ ω ∈ C c, p ω)) =
    ∑ c ∈ I, ∑ ω ∈ C c, p ω * Y ω := by
  refine Finset.sum_congr rfl ?_
  intro c hc
  exact mul_div_cancel₀ _ (hP c hc)

/-- 2. Exact Law of Total Variance (Rao–Blackwell Decomposition) & Guaranteed Variance Reduction:
    For ANY non-negative probability weights p(ω) ≥ 0 and ANY cluster partition C : ι → Finset α
    with positive block weights P(c) > 0, Hasenbusch's improved cluster estimator Y_imp has
    variance strictly ≤ the raw estimator variance:
      Var(Y_imp) + E[Var(Y | C)] = Var(Y),   and hence   Var(Y_imp) ≤ Var(Y) ! -/
theorem rao_blackwell_variance_reduction {α ι : Type*} (I : Finset ι) (C : ι → Finset α)
    (p Y : α → ℝ) (μ : ℝ)
    (hp : ∀ ω, 0 ≤ p ω)
    (hP : ∀ c ∈ I, ∑ ω ∈ C c, p ω ≠ 0) :
    let varImp := ∑ c ∈ I, (∑ ω ∈ C c, p ω) *
        (((∑ ω ∈ C c, p ω * Y ω) / (∑ ω ∈ C c, p ω)) - μ) ^ 2
    let varWithin := ∑ c ∈ I, ∑ ω ∈ C c, p ω *
        (Y ω - ((∑ x ∈ C c, p x * Y x) / (∑ x ∈ C c, p x))) ^ 2
    let varRaw := ∑ c ∈ I, ∑ ω ∈ C c, p ω * (Y ω - μ) ^ 2
    varRaw = varImp + varWithin ∧ varImp ≤ varRaw := by
  dsimp only
  have hdecomp :
      ∑ c ∈ I, ∑ ω ∈ C c, p ω * (Y ω - μ) ^ 2 =
      (∑ c ∈ I, (∑ ω ∈ C c, p ω) *
        (((∑ ω ∈ C c, p ω * Y ω) / (∑ ω ∈ C c, p ω)) - μ) ^ 2) +
      (∑ c ∈ I, ∑ ω ∈ C c, p ω *
        (Y ω - ((∑ x ∈ C c, p x * Y x) / (∑ x ∈ C c, p x))) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro c hc
    exact block_variance_pythagoras (C c) p Y μ (hP c hc)
  have hnn : 0 ≤ ∑ c ∈ I, ∑ ω ∈ C c, p ω *
      (Y ω - ((∑ x ∈ C c, p x * Y x) / (∑ x ∈ C c, p x))) ^ 2 := by
    refine Finset.sum_nonneg (fun c _ => Finset.sum_nonneg (fun ω _ => ?_))
    exact mul_nonneg (hp ω) (sq_nonneg _)
  exact ⟨hdecomp, by linarith⟩

#print axioms block_centered_sum_zero
#print axioms block_variance_pythagoras
#print axioms cluster_estimator_unbiased
#print axioms rao_blackwell_variance_reduction

end TierC_1512_02491
end
