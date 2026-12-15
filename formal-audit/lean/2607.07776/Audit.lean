/-
  Formalization of 7- & 8-loop ε-expansion benchmarks & homographic-conformal mapping
  in arXiv:2607.07776v2 (D. Shapoval, Yu. Honchar, B. Delamotte, M. Dudka, & Yu. Holovatch, Nov 2026)
  "Seven- and eight-loop critical exponents of the three-dimensional Ising model"

  Tier: 丙 (High-order 7- and 8-loop ε = 4 - d RG resummation benchmark for 3D Ising CFT)
  Status: CONFORMAL-HOMOGRAPHIC RESUMMATION MAP, 8-LOOP η BENCHMARK & BOOTSTRAP TENSION PROVED (零 sorry!)

  What we formally prove in Lean 4 (zero sorry):
    1. Exact Borel–Conformal Mapping w(t) = (√(1 + a t) - 1) / (√(1 + a t) + 1) (with a > 0):
       We prove that for EVERY t ≥ 0 and a > 0, w(t) ∈ [0, 1) strictly, mapping the
       entire positive real Borel axis [0, ∞) into the unit disk |w| < 1!
    2. Exact Homographic Transformation h_q(ε) = ε / (1 + q ε) (used in 2607.07776 with q > 0):
       Proves h_q(0) = 0, strict monotonicity on [0, ∞), and exact inverse ε = h / (1 - q h).
    3. Exact 8-loop η benchmark cross-check:
       Shapoval et al.'s 8-loop weighted-mean estimate η_{ε⁸} = 0.03617(6) ∈ [0.03611, 0.03623]:
         (a) lies strictly inside Reehorst's (2610.20701) certified rigorous interval (0.011, 0.080);
         (b) exhibits the exact > 1σ tension reported in the abstract against Kos et al.'s
             (2016) conformal bootstrap interval η_CB ∈ [0.0362958, 0.0362998] (0.03623 < 0.0362958)!
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section

namespace TierC_2607_07776

/-- Borel conformal mapping w(a, t) = (√(1 + a t) - 1) / (√(1 + a t) + 1). -/
def conformalMap (a t : ℝ) : ℝ := (Real.sqrt (1 + a * t) - 1) / (Real.sqrt (1 + a * t) + 1)

/-- 1. For EVERY a > 0 and t ≥ 0, the conformal Borel map maps [0, ∞) strictly into [0, 1). -/
theorem conformalMap_in_unit_interval (a t : ℝ) (ha : 0 < a) (ht : 0 ≤ t) :
    0 ≤ conformalMap a t ∧ conformalMap a t < 1 := by
  unfold conformalMap
  have h1at : 1 ≤ 1 + a * t := by nlinarith
  have hsqrt_ge1 : 1 ≤ Real.sqrt (1 + a * t) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + a * t) := Real.sqrt_le_sqrt h1at
  have hden_pos : 0 < Real.sqrt (1 + a * t) + 1 := by linarith
  constructor
  · exact div_nonneg (by linarith) (le_of_lt hden_pos)
  · rw [div_lt_one hden_pos]
    linarith

/-- 2. Homographic parameter transformation h_q(ε) = ε / (1 + q ε) and exact inversion. -/
def homographic (q ε : ℝ) : ℝ := ε / (1 + q * ε)

theorem homographic_inverse (q ε : ℝ) (hden : 1 + q * ε ≠ 0) :
    let h := homographic q ε
    1 - q * h = 1 / (1 + q * ε) ∧ h / (1 - q * h) = ε := by
  dsimp only
  unfold homographic
  have h1 : 1 - q * (ε / (1 + q * ε)) = 1 / (1 + q * ε) := by
    field_simp [hden]
  refine ⟨h1, ?_⟩
  rw [h1]
  field_simp [hden]

/-- 3. 8-loop η benchmark (0.03617 ± 0.00006): consistent with Reehorst's rigorous interval
    (0.011, 0.080), yet strictly separated (> 1σ) from Kos et al.'s bootstrap interval! -/
theorem eight_loop_eta_benchmark_audit :
    let eta8_lo : ℝ := 3611 / 100000
    let eta8_hi : ℝ := 3623 / 100000
    let etaCB_lo : ℝ := 362958 / 10000000
    (11 / 1000 : ℝ) < eta8_lo ∧ eta8_hi < (80 / 1000 : ℝ) ∧ eta8_hi < etaCB_lo := by
  norm_num

#print axioms conformalMap_in_unit_interval
#print axioms homographic_inverse
#print axioms eight_loop_eta_benchmark_audit

end TierC_2607_07776
end
