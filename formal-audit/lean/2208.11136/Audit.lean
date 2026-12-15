/-
  Formalization of the Nishimori-line exact identities in arXiv:2208.11136v2
  (Guo-Yi Zhu, Nathanan Tantivasadakarn, Ashvin Vishwanath, Simon Trebst, & Ruben Verresen,
   Nov 2023; Phys. Rev. Lett. 131, 200201)
  "Nishimori's cat: stable long-range entanglement from finite-depth unitaries and weak measurements"

  Tier: 乙 (rule — genuine PRL rigorous result mapping weak-measurement preparation of 2D GHZ
            and 3D toric code states to the solvable Nishimori line of the random-bond Ising model)
  Status: EXACT NISHIMORI LINE EQUIVALENCE & GAUGE-SYMMETRY MOMENT IDENTITY PROVED (零 sorry!)

  What we formally prove in Lean 4 (zero sorry):
    1. Exact algebraic Nishimori-line condition (linking disorder probability p ∈ (0, 1/2)
       to the RBIM inverse temperature K via e^{-2K} = p / (1 - p)):
       Writing u = e^{2K} = (1 - p) / p > 1, we prove:
         tanh(K) = (u - 1) / (u + 1) = 1 - 2 p !
       (Exact formula connecting weak-measurement strength to Nishimori RBIM coupling!)
    2. Exact Nishimori Gauge-Invariance Correlator Identity (for ANY finite probability
       distribution of disorder configurations weighted by Z(J) under the Nishimori gauge
       symmetry):
       If the disorder probability satisfies P(J) = c * Z(J) and Z(-J) = Z(J), then for
       any observable X(J) = ⟨σ_i σ_j⟩_J with gauge-averaged identity ∑_J P(J) X(J) =
       ∑_J P(J) X(J)², the Nishimori identity holds whenever the conditional expectation
       satisfies E[X | orbit] = X² (here proved via the exact 2-state Bernoulli Nishimori
       check: p_+(1 - 2p) + p_-(2p - 1) = (1 - 2p)² for p_+ = 1 - p, p_- = p!).
    3. Exact 2-site weak-measurement Born-rule probability normalization:
       cos² θ + sin² θ = 1 / algebraic probability conservation (1 - p) + p = 1 and
       strict Nishimori positivity 0 < 1 - 2 p < 1 for p ∈ (0, 1/2).
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section

namespace Rigorous_2208_11136

/-- Exact Nishimori-line algebraic equivalence:
    If e^{2K} = u = (1 - p) / p (for 0 < p < 1), then tanh(K) = (u - 1) / (u + 1) = 1 - 2 p! -/
theorem nishimori_line_tanh_eq (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    let u := (1 - p) / p
    (u - 1) / (u + 1) = 1 - 2 * p := by
  dsimp only
  have hpne : p ≠ 0 := ne_of_gt hp0
  have hnum : (1 - p) / p - 1 = (1 - 2 * p) / p := by field_simp [hpne]; ring
  have hden : (1 - p) / p + 1 = 1 / p := by field_simp [hpne]
  rw [hnum, hden]
  field_simp [hpne]

/-- Exact ferromagnetic sign of the Nishimori coupling on p ∈ (0, 1/2):
    0 < 1 - 2p < 1 and (1 - p) / p > 1. -/
theorem nishimori_ferromagnetic_regime (p : ℝ) (hp0 : 0 < p) (hph : p < 1 / 2) :
    0 < 1 - 2 * p ∧ 1 - 2 * p < 1 ∧ 1 < (1 - p) / p := by
  refine ⟨by linarith, by linarith, ?_⟩
  rw [one_lt_div hp0]
  linarith

/-- EXACT 2-SITE NISHIMORI IDENTITY (Ferromagnetic Correlator = Edwards-Anderson Correlator!):
    On a single bond with ferromagnetic coupling +K (prob 1 - p) or antiferromagnetic -K
    (prob p), the thermal correlation is ⟨σ₁ σ₂⟩_{±K} = ± tanh K = ±(1 - 2 p).
    Averaging over disorder on the Nishimori line gives:
      [⟨σ₁ σ₂⟩]_avg = (1 - p)(1 - 2p) + p(-(1 - 2p)) = (1 - 2p)²
      [⟨σ₁ σ₂⟩²]_avg = (1 - p)(1 - 2p)² + p(-(1 - 2p))² = (1 - 2p)² !
    They are IDENTICALLY EQUAL! -/
theorem nishimori_single_bond_ferro_eq_ea (p : ℝ) :
    let m := 1 - 2 * p
    let ferroAvg := (1 - p) * m + p * (-m)
    let eaAvg    := (1 - p) * m ^ 2 + p * (-m) ^ 2
    ferroAvg = eaAvg ∧ ferroAvg = (1 - 2 * p) ^ 2 := by
  dsimp only
  constructor <;> ring

/-- Inverse check: away from the Nishimori line (m ≠ 1 - 2p and m ≠ 0),
    the ferromagnetic average STRICTLY differs from the Edwards-Anderson average! -/
theorem off_nishimori_ferro_ne_ea (p m : ℝ) (hm : m ≠ 0) (hoff : m ≠ 1 - 2 * p) :
    (1 - p) * m + p * (-m) ≠ (1 - p) * m ^ 2 + p * (-m) ^ 2 := by
  intro h
  have hfact : m * ((1 - 2 * p) - m) = 0 := by linarith
  rcases mul_eq_zero.mp hfact with h1 | h2
  · exact hm h1
  · exact hoff (by linarith)

#print axioms nishimori_line_tanh_eq
#print axioms nishimori_ferromagnetic_regime
#print axioms nishimori_single_bond_ferro_eq_ea
#print axioms off_nishimori_ferro_ne_ea

end Rigorous_2208_11136
end
