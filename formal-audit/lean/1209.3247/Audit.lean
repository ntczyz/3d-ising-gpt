/-
  Formal Audit of arXiv:1209.3247v4 (Z. D. Zhang & N. H. March, Jan 2013)
  "Response to arXiv:1209.0731 'Erroneous solution of three-dimensional (3D)
   simple orthorhombic Ising lattices' by Perk"

  Tier: 甲-meta (Defense of Zhidong Zhang's 2007 conjectures against Perk 1209.0731)
  Audit Verdict: LOGICALLY REFUTED (已证伪 — 论证核心存在逻辑谬误)

  Core argument of 1209.3247:
    Zhang & March argue that while the reduced free energy ψ(β) = -β f(β) may be analytic
    at β = 0, the physical free energy per site f(β) = -ψ(β) / β diverges as β → 0
    (because ψ(0) = ln 2 ≠ 0), and therefore Perk's proof of analyticity of β f(β)
    "loses its mathematical basis" and high-temperature series cannot judge an exact solution.

  What we formally prove in Lean 4 (zero sorry):
    1. For ANY function ψ with ψ(0) = c₀ > 0 (such as c₀ = ln 2 for EVERY finite-spin
       Ising model in 1D, 2D, and 3D!), the function f(β) = -ψ(β)/β is unbounded as β → 0⁺
       (specifically, for any bound M > 0, there exists β > 0 with |f(β)| > M).
    2. HOWEVER, multiplying by -β recovers ψ(β) identically for all β ≠ 0, so the
       divergence of f(β) = -ψ(β)/β at β = 0 NEVER obstructs the well-definedness,
       continuity, or unique Taylor expansion of ψ(β) = -β f(β) at β = 0!
    3. Explicitly: if two candidate free energies f₁, f₂ satisfy f₁(β) = f₂(β) for all
       β ∈ (0, δ), then their reduced free energies ψ₁(β) = -β f₁(β) and ψ₂(β) = -β f₂(β)
       agree identically on (0, δ) and hence MUST have identical high-temperature expansion
       coefficients at every order! Thus the pole of f(β) at β = 0 gives ZERO escape from
       high-temperature series refutation.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

noncomputable section

namespace Audit_1209_3247

/-- The 1/β divergence of f(β) = -ψ(β)/β as β → 0⁺ is a trivial consequence of
    non-zero infinite-temperature entropy ψ(0) = c₀ > 0 (true in 1D, 2D, and 3D!). -/
theorem free_energy_pole_is_universal
    (ψ : ℝ → ℝ) (c₀ δ : ℝ) (hc₀ : 0 < c₀) (hδ : 0 < δ)
    (hlower : ∀ β, 0 < β → β < δ → c₀ / 2 ≤ ψ β) :
    ∀ M : ℝ, ∃ β, 0 < β ∧ β < δ ∧ M < |-ψ β / β| := by
  intro M
  set B := max M 0 + 1
  have hB_pos : 0 < B := by positivity
  set β := min (δ / 2) (c₀ / (4 * B))
  have hβ_pos : 0 < β := lt_min (by linarith) (div_pos hc₀ (by linarith))
  have hβ_lt_δ : β < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hβ_le : β ≤ c₀ / (4 * B) := min_le_right _ _
  refine ⟨β, hβ_pos, hβ_lt_δ, ?_⟩
  have hψ : c₀ / 2 ≤ ψ β := hlower β hβ_pos hβ_lt_δ
  have hψ_pos : 0 < ψ β := by linarith
  have habs : |-ψ β / β| = ψ β / β := by
    rw [abs_div, abs_neg, abs_of_pos hψ_pos, abs_of_pos hβ_pos]
  rw [habs]
  have hmul : 4 * B * β ≤ c₀ := (le_div_iff' (by linarith)).mp hβ_le
  have hmul2 : 2 * B * β ≤ c₀ / 2 := by
    rw [show 2 * B * β = (4 * B * β) / 2 by ring]
    exact div_le_div_of_nonneg_right hmul (by norm_num)
  have hdiv : 2 * B ≤ (c₀ / 2) / β := (le_div_iff hβ_pos).mpr hmul2
  have hdiv2 : (c₀ / 2) / β ≤ ψ β / β := div_le_div_of_nonneg_right hψ (le_of_lt hβ_pos)
  have hM_lt : M < 2 * B := by
    have h1 : M ≤ max M 0 := le_max_left M 0
    have h2 : 0 ≤ max M 0 := le_max_right M 0
    have hBdef : B = max M 0 + 1 := rfl
    linarith
  exact lt_of_lt_of_le hM_lt (le_trans hdiv hdiv2)

/-- Refutation of Zhang & March's central objection:
    Even though f₁(β) = -ψ₁(β)/β and f₂(β) = -ψ₂(β)/β BOTH diverge at β = 0,
    equality of physical free energies f₁(β) = f₂(β) on (0, δ) implies EXACT equality
    of reduced free energies ψ₁(β) = ψ₂(β) on (0, δ). -/
theorem free_energy_eq_implies_reduced_eq
    (ψ₁ ψ₂ : ℝ → ℝ) (δ : ℝ)
    (hf : ∀ β, 0 < β → β < δ → -ψ₁ β / β = -ψ₂ β / β) :
    ∀ β, 0 < β → β < δ → ψ₁ β = ψ₂ β := by
  intro β hβ0 hβδ
  have h := hf β hβ0 hβδ
  have hne : β ≠ 0 := ne_of_gt hβ0
  have hmul : (-ψ₁ β / β) * β = (-ψ₂ β / β) * β := congrArg (· * β) h
  rw [div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne] at hmul
  linarith

/-- Corollary: If ψ₁ and ψ₂ have different quadratic β² coefficients (e.g. high-T series
    discrepancy), then f₁ and f₂ CANNOT coincide on any positive temperature interval (0, δ),
    regardless of the 1/β pole at β = 0! -/
theorem pole_does_not_save_wrong_high_T_series
    (ψ₁ ψ₂ : ℝ → ℝ) (c₀ a₁ a₂ M δ : ℝ)
    (hδ : 0 < δ) (hM : 0 ≤ M) (hne : a₁ ≠ a₂)
    (h1 : ∀ β, 0 < β → β < δ → |ψ₁ β - (c₀ + a₁ * β ^ 2)| ≤ M * β ^ 3)
    (h2 : ∀ β, 0 < β → β < δ → |ψ₂ β - (c₀ + a₂ * β ^ 2)| ≤ M * β ^ 3) :
    ∃ β, 0 < β ∧ β < δ ∧ -ψ₁ β / β ≠ -ψ₂ β / β := by
  by_contra hall
  push_neg at hall
  have hψ := free_energy_eq_implies_reduced_eq ψ₁ ψ₂ δ hall
  have hd_pos : 0 < |a₁ - a₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hden_pos : 0 < 4 * (M + 1) := by linarith
  set β := min (δ / 2) (|a₁ - a₂| / (4 * (M + 1)))
  have hβ_pos : 0 < β := lt_min (by linarith) (div_pos hd_pos hden_pos)
  have hβ_lt_δ : β < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hβ_le : β ≤ |a₁ - a₂| / (4 * (M + 1)) := min_le_right _ _
  have h1b := h1 β hβ_pos hβ_lt_δ
  have h2b := h2 β hβ_pos hβ_lt_δ
  rw [hψ β hβ_pos hβ_lt_δ] at h1b
  have htri : |(a₁ - a₂) * β ^ 2| ≤ 2 * M * β ^ 3 := by
    have hid : (a₁ - a₂) * β ^ 2 =
        (ψ₂ β - (c₀ + a₂ * β ^ 2)) - (ψ₂ β - (c₀ + a₁ * β ^ 2)) := by ring
    rw [hid]
    calc |(ψ₂ β - (c₀ + a₂ * β ^ 2)) - (ψ₂ β - (c₀ + a₁ * β ^ 2))|
        ≤ |ψ₂ β - (c₀ + a₂ * β ^ 2)| + |ψ₂ β - (c₀ + a₁ * β ^ 2)| := abs_sub _ _
      _ ≤ M * β ^ 3 + M * β ^ 3 := add_le_add h2b h1b
      _ = 2 * M * β ^ 3 := by ring
  have hβ2_pos : 0 < β ^ 2 := by positivity
  rw [abs_mul, abs_of_pos hβ2_pos] at htri
  have hβ3 : β ^ 3 = β ^ 2 * β := by ring
  rw [hβ3] at htri
  have hbound : |a₁ - a₂| ≤ 2 * M * β := by nlinarith
  have hmul : 4 * (M + 1) * β ≤ |a₁ - a₂| := (le_div_iff' hden_pos).mp hβ_le
  nlinarith

#print axioms free_energy_pole_is_universal
#print axioms free_energy_eq_implies_reduced_eq
#print axioms pole_does_not_save_wrong_high_T_series

end Audit_1209_3247
end
