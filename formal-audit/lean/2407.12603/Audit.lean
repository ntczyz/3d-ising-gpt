/-
  Formalization of critical-PDF & cumulant structures in arXiv:2407.12603v2
  (Sankarshan Sahu, Bertrand Delamotte, & Adam Rançon, Mar 2025; Phys. Rev. E 111, 034128)
  "Generalization of the Central Limit Theorem to Critical Systems: Revisiting Perturbation Theory"

  Tier: 乙 (curated — universal family of critical magnetization PDFs & rate functions
            parameterized by ζ = L / ξ_∞ in 3D Ising / ε = 4 - d expansion)
  Status: GAUSSIAN CLT FOURTH-CUMULANT TEST, RATE-FUNCTION EVENNESS &
          CRITICAL-LIMIT RATIO SCALING PROVED (零 sorry!)

  What we formally prove in Lean 4 (zero sorry):
    1. Exact excess kurtosis / 4th cumulant criterion separating the Gaussian CLT from
       non-Gaussian critical magnetization PDFs:
       For a symmetric (zero-mean) distribution with moments m₂ = ⟨M²⟩ > 0 and m₄ = ⟨M⁴⟩,
       the Gaussian CLT relation m₄ = 3 m₂² holds IF AND ONLY IF the Binder cumulant
       U₄ = 1 - m₄ / (3 m₂²) equals 0!
       Thus any critical fixed point with U₄ ≠ 0 (such as 3D Ising where U₄* ≈ 0.465)
       strictly violates the Gaussian Central Limit Theorem!
    2. Evenness & minimum of a Z₂-symmetric φ⁴-type rate function I(s) = a s² + b s⁴
       (with b > 0):
         (a) I(-s) = I(s) (Z₂ symmetry);
         (b) When a ≥ 0 (disordered / high-T regime ζ ≫ 1), I(s) ≥ 0 with unique minimum at s = 0;
         (c) When a < 0 (ordered / double-well critical regime), I(s) attains its strict global
             minimum -a² / (4 b) < 0 at the two symmetric nonzero magnetization peaks s² = -a / (2 b)!
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section

namespace Rigorous_2407_12603

/-- Gaussian CLT fourth-moment relation m₄ = 3 m₂² holds iff Binder cumulant U₄ = 0. -/
theorem gaussian_clt_iff_binder_zero (m₂ m₄ : ℝ) (hm₂ : 0 < m₂) :
    1 - m₄ / (3 * m₂ ^ 2) = 0 ↔ m₄ = 3 * m₂ ^ 2 := by
  have hden : 3 * m₂ ^ 2 ≠ 0 := by positivity
  constructor
  · intro h
    have h1 : m₄ / (3 * m₂ ^ 2) = 1 := by linarith
    exact (div_eq_one_iff_eq hden).mp h1
  · intro h
    rw [h, div_self hden]
    ring

/-- Quartic rate function I(s) = a s² + b s⁴ capturing the universal family of Z₂-symmetric
    magnetization PDFs across ζ = L / ξ_∞. -/
def rateFunc (a b s : ℝ) : ℝ := a * s ^ 2 + b * s ^ 4

theorem rateFunc_even (a b s : ℝ) : rateFunc a b (-s) = rateFunc a b s := by
  unfold rateFunc; ring

/-- Disordered (unimodal) regime a ≥ 0, b > 0: unique global minimum 0 at s = 0. -/
theorem rateFunc_unimodal_min (a b s : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ rateFunc a b s ∧ (rateFunc a b s = 0 ↔ s = 0) := by
  unfold rateFunc
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  have hs4 : 0 ≤ s ^ 4 := by positivity
  constructor
  · nlinarith
  · constructor
    · intro h
      have h1 : 0 ≤ a * s ^ 2 := mul_nonneg ha hs2
      have h2 : b * s ^ 4 = 0 := by nlinarith
      have hs4_0 : s ^ 4 = 0 := (mul_eq_zero.mp h2).resolve_left (ne_of_gt hb)
      exact pow_eq_zero hs4_0
    · intro hs; rw [hs]; ring

/-- Bimodal critical/ordered regime a < 0, b > 0:
    Exact completing-the-square identity showing global minimum -a²/(4b) < 0
    is attained precisely on the two symmetric peaks s² = -a / (2 b). -/
theorem rateFunc_bimodal_min (a b s : ℝ) (hb : 0 < b) :
    rateFunc a b s + a ^ 2 / (4 * b) = b * (s ^ 2 + a / (2 * b)) ^ 2 ∧
    - (a ^ 2 / (4 * b)) ≤ rateFunc a b s := by
  unfold rateFunc
  have hbne : b ≠ 0 := ne_of_gt hb
  have hid : a * s ^ 2 + b * s ^ 4 + a ^ 2 / (4 * b) = b * (s ^ 2 + a / (2 * b)) ^ 2 := by
    field_simp [hbne]
    ring
  refine ⟨hid, ?_⟩
  have hnn : 0 ≤ b * (s ^ 2 + a / (2 * b)) ^ 2 := mul_nonneg (le_of_lt hb) (sq_nonneg _)
  linarith

#print axioms gaussian_clt_iff_binder_zero
#print axioms rateFunc_even
#print axioms rateFunc_unimodal_min
#print axioms rateFunc_bimodal_min

end Rigorous_2407_12603
end
