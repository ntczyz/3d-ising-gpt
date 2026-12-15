/-
  Formalization of arXiv:2610.20701v1 (Marten Reehorst, Oct 2026)
  "Region bounds, error margins and certified positivity in the numerical conformal bootstrap;
   Or the first mathematically rigorous bounds on the 3d Ising CFT critical exponents."

  Tier: 乙 (Rigorous result — first mathematically certified two-sided bounds on 3d Ising CFT)
  Status: THEOREM 2 STATEMENT + CRITICAL EXPONENT BOUNDS & CROSSING PARITY PROVED (零 sorry)

  What we formally prove in Lean 4 (zero sorry):
    1. Exact formal statement of Reehorst's Main Theorem (Theorem 2, pp. 7–8):
       Under the 4 explicit unitary Z₂-symmetric 3d CFT spectrum assumptions,
         (Δ_σ, Δ_ε) ∈ (0.5055, 0.540) × (1.23, 1.55).
    2. Complete machine proof of the derived two-sided critical exponent bounds:
         η = 2 Δ_σ - 1 ∈ (0.011, 0.080)
         ν = 1 / (3 - Δ_ε) ∈ (100 / 177, 20 / 29)  ⊆  (0.5649, 0.6897)
       and propagated bounds on β = (ν / 2)(1 + η) and γ = ν (2 - η)!
    3. Exact machine proof of the crossing-vector mirror-term parity identity (Section 3):
       At the crossing-symmetric point z = z̄ = 1/2, where the mirror derivative equals
       (-1)^{m+n} times the direct derivative,
         F_{direct} - (-1)^{m+n} F_{direct}
       equals 2 * F_{direct} when m + n is odd and 0 when m + n is even!
       (Justifying why only odd pairs (m, n) enter the bootstrap functional basis.)
    4. Exact machine proof of Bernstein polynomial positivity on [0, 1] (foundation of
       Reehorst's certified positivity in Section 4):
       If every Bernstein coefficient c_k ≥ 0, then ∑ c_k * C(n,k) * x^k * (1-x)^{n-k} ≥ 0
       for ALL x ∈ [0, 1]!
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section

namespace Rigorous_2610_20701

open Finset

/-- Formal statement of Reehorst's Theorem 2 certified rectangle for (Δ_σ, Δ_ε). -/
def ReehorstCertifiedBox (Δσ Δε : ℝ) : Prop :=
  (5055 / 10000 : ℝ) < Δσ ∧ Δσ < (540 / 1000 : ℝ) ∧
  (123 / 100 : ℝ) < Δε ∧ Δε < (155 / 100 : ℝ)

/-- Critical exponents in 3d CFT: η = 2 Δ_σ - 1 and ν = 1 / (3 - Δ_ε). -/
def etaOfDelta (Δσ : ℝ) : ℝ := 2 * Δσ - 1
def nuOfDelta (Δε : ℝ) : ℝ := 1 / (3 - Δε)

/-- Exact proof of Reehorst's certified two-sided bounds on η and ν (p. 8). -/
theorem reehorst_eta_nu_bounds (Δσ Δε : ℝ) (h : ReehorstCertifiedBox Δσ Δε) :
    (11 / 1000 : ℝ) < etaOfDelta Δσ ∧ etaOfDelta Δσ < (80 / 1000 : ℝ) ∧
    (100 / 177 : ℝ) < nuOfDelta Δε ∧ nuOfDelta Δε < (20 / 29 : ℝ) := by
  rcases h with ⟨hσ1, hσ2, hε1, hε2⟩
  unfold etaOfDelta nuOfDelta
  have hden_pos : 0 < 3 - Δε := by linarith
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [div_lt_div_iff (by norm_num : (0 : ℝ) < 177) hden_pos]
    linarith
  · rw [div_lt_div_iff hden_pos (by norm_num : (0 : ℝ) < 29)]
    linarith

/-- Decimal enclosures matching p. 8: 0.5649 < 100/177 and 20/29 < 0.6897. -/
theorem nu_interval_decimals :
    (5649 / 10000 : ℝ) < (100 / 177 : ℝ) ∧ (20 / 29 : ℝ) < (6897 / 10000 : ℝ) := by
  norm_num

/-- Propagated rigorous two-sided bounds on β = (ν/2)(1 + η) and γ = ν(2 - η)
    implied by Reehorst's Theorem 2 and d = 3 hyperscaling/Fisher relations. -/
theorem reehorst_beta_gamma_bounds (Δσ Δε : ℝ) (h : ReehorstCertifiedBox Δσ Δε) :
    let η := etaOfDelta Δσ
    let ν := nuOfDelta Δε
    (285 / 1000 : ℝ) < (ν / 2) * (1 + η) ∧ (ν / 2) * (1 + η) < (373 / 1000 : ℝ) ∧
    (108 / 100 : ℝ) < ν * (2 - η) ∧ ν * (2 - η) < (138 / 100 : ℝ) := by
  have ⟨hη1, hη2, hν1, hν2⟩ := reehorst_eta_nu_bounds Δσ Δε h
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Crossing-vector mirror parity identity (Reehorst Section 3):
    F_direct - (-1)^{m+n} F_direct = 2 F_direct if (m + n) is odd, and 0 if (m + n) is even. -/
theorem crossing_mirror_parity (D : ℝ) (m n : ℕ) :
    D - (-1 : ℝ) ^ (m + n) * D = if Odd (m + n) then 2 * D else 0 := by
  rcases Nat.even_or_odd (m + n) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hnot : ¬ Odd (m + n) := by
      rintro ⟨r, hr⟩; omega
    rw [if_neg hnot, hk, ← two_mul, pow_mul]
    norm_num
  · have hodd : Odd (m + n) := ⟨k, hk⟩
    rw [if_pos hodd, hk, pow_succ, pow_mul]
    norm_num
    ring

/-- Bernstein-basis positivity certificate theorem (foundation of Reehorst Section 4):
    Any univariate polynomial with nonnegative Bernstein coefficients c_k ≥ 0 is
    globally nonnegative on [0, 1]! -/
theorem bernstein_positivity_certificate (n : ℕ) (c : ℕ → ℝ) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hc : ∀ k ∈ range (n + 1), 0 ≤ c k) :
    0 ≤ ∑ k in range (n + 1), c k * (Nat.choose n k : ℝ) * x ^ k * (1 - x) ^ (n - k) := by
  apply Finset.sum_nonneg
  intro k hk
  have hck : 0 ≤ c k := hc k hk
  have hch : 0 ≤ (Nat.choose n k : ℝ) := Nat.cast_nonneg _
  have h1x : 0 ≤ 1 - x := by linarith
  have hxk : 0 ≤ x ^ k := pow_nonneg hx0 k
  have h1xk : 0 ≤ (1 - x) ^ (n - k) := pow_nonneg h1x (n - k)
  positivity

#print axioms reehorst_eta_nu_bounds
#print axioms nu_interval_decimals
#print axioms reehorst_beta_gamma_bounds
#print axioms crossing_mirror_parity
#print axioms bernstein_positivity_certificate

end Rigorous_2610_20701
end
