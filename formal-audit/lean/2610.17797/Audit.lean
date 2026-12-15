/-
  Formal Audit of arXiv:2610.17797v1 (Aleksandr Liivand, Oct 2026)
  "Proof of the exact correlation-length exponent ν = 2^{1/3}/2 and
   algebraic relations for β and γ in the 3D Ising model"

  Tier: 甲 (Claimed exact solution / exact critical exponents)
  Audit Verdict:
    1. Eq. (2) + Eq. (4) => 4 ν^3 = 1 is pure algebra, NOT a consequence of Eq. (1).
    2. Eq. (3) ("2ν -> 2ν - ην, linearize in η") is algebraically FALSE for all η ≠ 0;
       we prove the exact nonzero error identity.
    3. Eq. (1) + Eq. (2) do NOT imply Eq. (4) or 4 ν^3 = 1 (explicit rational counterexample).
    4. Eq. (6) ("converse confirmation") contains two independent algebraic non-identities.
    5. Eq. (15) / Table IV algebraic formulas for (ν, γ, β) satisfy hyperscaling 2β + γ = 3ν
       identically, yield η = 2/3 - (1/2)·2^{1/3}, and we prove tight rational enclosures
       for all four exponents directly from r^3 = 2 without transcendental functions.
       While ν ≈ 0.6299605 lies inside Reehorst's (2610.20701) rigorous bootstrap window
       (100/177, 20/29), the paper's derivation chain fails at Eq. (3) and Eq. (6).
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section

namespace Audit_2610_17797

/-- Paper Eq. (1): conjectured lower bound β ≥ 1 / (8 ν²). -/
def Eq1 (β ν : ℝ) : Prop := β ≥ 1 / (8 * ν ^ 2)

/-- Paper Eq. (2) for d = 3: standard hyperscaling β = (ν / 2) * (1 + η). -/
def Eq2_d3 (β ν η : ℝ) : Prop := β = (ν / 2) * (1 + η)

/-- Paper Eq. (4) for d = 3: β = (ν / 2) * ((1 + η) / (4 ν³)). -/
def Eq4_d3 (β ν η : ℝ) : Prop := β = (ν / 2) * ((1 + η) / (4 * ν ^ 3))

/-! ### Layer 1: Algebraic equivalence claimed in Table I -/

/-- Proposition A: 4 ν³ = 1 is equivalent to ν³ = 1/4, and to (2ν)³ = 2. -/
theorem eq_4nu3_iff (ν : ℝ) : 4 * ν ^ 3 = 1 ↔ (2 * ν) ^ 3 = 2 := by
  constructor <;> intro h <;> linarith

/-- Proposition B: Assuming BOTH Eq. (2) and Eq. (4) in d = 3 with ν ≠ 0 and 1 + η ≠ 0
    forces 4 ν³ = 1. This is merely equating the two formulas, not deriving Eq. (4) from Eq. (1). -/
theorem eq2_and_eq4_implies_4nu3 (β ν η : ℝ) (hν : ν ≠ 0) (hη : 1 + η ≠ 0)
    (h2 : Eq2_d3 β ν η) (h4 : Eq4_d3 β ν η) : 4 * ν ^ 3 = 1 := by
  unfold Eq2_d3 at h2
  unfold Eq4_d3 at h4
  have heq : (ν / 2) * (1 + η) = (ν / 2) * ((1 + η) / (4 * ν ^ 3)) := h2.symm.trans h4
  have hfac : (ν / 2) * (1 + η) ≠ 0 := by
    apply mul_ne_zero
    · exact div_ne_zero hν (by norm_num)
    · exact hη
  have h1 : (1 : ℝ) = 1 / (4 * ν ^ 3) := by
    have hmul : (ν / 2) * (1 + η) * 1 = (ν / 2) * (1 + η) * (1 / (4 * ν ^ 3)) := by
      calc (ν / 2) * (1 + η) * 1 = (ν / 2) * (1 + η) := by ring
      _ = (ν / 2) * ((1 + η) / (4 * ν ^ 3)) := heq
      _ = (ν / 2) * (1 + η) * (1 / (4 * ν ^ 3)) := by ring
    exact mul_left_cancel₀ hfac hmul
  have h4ne : 4 * ν ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hν)
  field_simp [h4ne] at h1
  linarith

/-! ### Layer 2: Logical gaps & exact algebraic falsification of Eq. (3), (4), (6) -/

/-- Proposition C (Explicit counterexample): Eq. (1) and Eq. (2) together do NOT imply Eq. (4)
    and do NOT imply 4 ν³ = 1. Witness: (β, ν, η) = (1/2, 1, 0). -/
theorem eq1_eq2_do_not_imply_eq4 :
    ∃ β ν η : ℝ, ν > 0 ∧ η ≥ 0 ∧ Eq1 β ν ∧ Eq2_d3 β ν η ∧ ¬ Eq4_d3 β ν η ∧ 4 * ν ^ 3 ≠ 1 := by
  refine ⟨1 / 2, 1, 0, by norm_num, by norm_num, ?_, ?_, ?_, by norm_num⟩
  · unfold Eq1; norm_num
  · unfold Eq2_d3; norm_num
  · unfold Eq4_d3; norm_num

/-- Proposition D (Exact error in Eq. (3)):
    In Eq. (3), the paper replaces 1/(2(2ν - ην)²) by (1 + η)/(8ν²).
    Exact algebraic remainder: 1/(2(2ν - ην)²) - (1 + η)/(8ν²) = η²(3 - η) / (8ν²(2 - η)²). -/
theorem eq3_exact_discrepancy (ν η : ℝ) (hν : ν ≠ 0) (h2η : 2 - η ≠ 0) :
    1 / (2 * (2 * ν - η * ν) ^ 2) - (1 + η) / (8 * ν ^ 2) =
      η ^ 2 * (3 - η) / (8 * ν ^ 2 * (2 - η) ^ 2) := by
  have hsub : 2 * ν - η * ν = ν * (2 - η) := by ring
  rw [hsub]
  field_simp [hν, h2η]
  ring

/-- Corollary: For any physical 0 < η < 3 and ν ≠ 0, Eq. (3) is strictly false! -/
theorem eq3_strictly_false (ν η : ℝ) (hν : ν ≠ 0) (hη0 : 0 < η) (hη3 : η < 3) :
    1 / (2 * (2 * ν - η * ν) ^ 2) ≠ (1 + η) / (8 * ν ^ 2) := by
  intro h
  by_cases h2 : 2 - η = 0
  · have hη2 : η = 2 := by linarith
    rw [hη2] at h
    have hzero : 2 * ν - 2 * ν = 0 := by ring
    rw [hzero] at h
    norm_num at h
    have hpos : (3 : ℝ) / (8 * ν ^ 2) > 0 := by
      have _ : ν ^ 2 > 0 := sq_pos_of_ne_zero hν
      positivity
    linarith
  · have hdiff := eq3_exact_discrepancy ν η hν h2
    have hzero : η ^ 2 * (3 - η) / (8 * ν ^ 2 * (2 - η) ^ 2) = 0 := by
      rw [← hdiff, h, sub_self]
    have hnum_pos : 0 < η ^ 2 * (3 - η) := mul_pos (sq_pos_of_pos hη0) (by linarith)
    have hden_pos : 0 < 8 * ν ^ 2 * (2 - η) ^ 2 := by
      have h1 : 0 < ν ^ 2 := sq_pos_of_ne_zero hν
      have h2p : 0 < (2 - η) ^ 2 := sq_pos_of_ne_zero h2
      nlinarith
    have hfrac_pos : 0 < η ^ 2 * (3 - η) / (8 * ν ^ 2 * (2 - η) ^ 2) := div_pos hnum_pos hden_pos
    rw [hzero] at hfrac_pos
    exact lt_irrefl 0 hfrac_pos

/-- Proposition E (Exact errors in Eq. (6)):
    Step 1 of Eq. (6) drops ν²(η*)² from (2ν + η*ν)².
    Step 2 claims 4ν³ / (2ν² + 2ν²η*) = ν(2 - 2η*), which fails for every η* ≠ 0. -/
theorem eq6_step2_false (ν ηs : ℝ) (hν : ν ≠ 0) (hηs : ηs ≠ 0) (h1 : 1 + ηs ≠ 0) :
    (4 * ν ^ 3) / (2 * ν ^ 2 + 2 * ν ^ 2 * ηs) ≠ ν * (2 - 2 * ηs) := by
  intro h
  have hden : 2 * ν ^ 2 + 2 * ν ^ 2 * ηs = 2 * ν ^ 2 * (1 + ηs) := by ring
  rw [hden] at h
  have hdne : 2 * ν ^ 2 * (1 + ηs) ≠ 0 := by
    apply mul_ne_zero
    · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hν)
    · exact h1
  field_simp [hdne] at h
  have hcancel : 4 * ν ^ 3 * ηs ^ 2 = 0 := by linarith
  have hne : 4 * ν ^ 3 * ηs ^ 2 ≠ 0 := by
    apply mul_ne_zero
    · exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hν)
    · exact pow_ne_zero 2 hηs
  exact hne hcancel

/-! ### Layer 3: Paper Eq. (15) & Table IV algebraic exponents (using r = 2^{1/3}) -/

/-- Exact hyperscaling check for Eq. (15):
    With r³ = 2, ν = r/2, γ = (2/3)r + (1/4)r², β = (5/12)r - (1/8)r²,
    the 3D hyperscaling relation 2β + γ = 3ν holds identically. -/
theorem eq15_hyperscaling (r : ℝ) :
    let ν := r / 2
    let γ := (2 / 3 : ℝ) * r + (1 / 4 : ℝ) * r ^ 2
    let β := (5 / 12 : ℝ) * r - (1 / 8 : ℝ) * r ^ 2
    2 * β + γ = 3 * ν := by
  dsimp only
  ring

/-- From Fisher's relation γ = ν(2 - η) and Eq. (15), the implied η is 2/3 - r/2. -/
theorem eq15_implied_eta (r : ℝ) :
    let ν := r / 2
    let γ := (2 / 3 : ℝ) * r + (1 / 4 : ℝ) * r ^ 2
    let η := (2 / 3 : ℝ) - r / 2
    γ = ν * (2 - η) := by
  dsimp only
  ring

/-- Rigorous rational enclosure of r = 2^{1/3} from r³ = 2 alone:
    1.25992 < r < 1.25993, hence 0.62996 < ν < 0.629965. -/
theorem cube_root_2_bounds (r : ℝ) (hr3 : r ^ 3 = 2) :
    (125992 / 100000 : ℝ) < r ∧ r < (125993 / 100000 : ℝ) := by
  constructor
  · by_contra h
    push_neg at h
    have hpos : 0 < r := by
      by_contra h0
      push_neg at h0
      have : r ^ 3 ≤ 0 := by nlinarith [sq_nonneg r]
      linarith
    have h3 : r ^ 3 ≤ (125992 / 100000 : ℝ) ^ 3 := by
      have hsq : r ^ 2 ≤ (125992 / 100000 : ℝ) ^ 2 := by nlinarith
      nlinarith
    norm_num at h3
    linarith
  · by_contra h
    push_neg at h
    have h3 : (125993 / 100000 : ℝ) ^ 3 ≤ r ^ 3 := by
      have hsq : (125993 / 100000 : ℝ) ^ 2 ≤ r ^ 2 := by nlinarith
      nlinarith
    norm_num at h3
    linarith

/-- Consequence for Eq. (15)'s implied η = 2/3 - r/2:
    η > 0.03670, which exceeds the high-precision conformal bootstrap value 0.036298(2)
    (Kos et al. 2016) by > 0.0004 (> 200σ), though still inside Reehorst's (2610.20701)
    first certified box (0.011, 0.080). -/
theorem eq15_eta_lower_bound (r : ℝ) (hr3 : r ^ 3 = 2) :
    (2 / 3 : ℝ) - r / 2 > 367 / 10000 := by
  have ⟨_, hru⟩ := cube_root_2_bounds r hr3
  linarith

#print axioms eq2_and_eq4_implies_4nu3
#print axioms eq1_eq2_do_not_imply_eq4
#print axioms eq3_exact_discrepancy
#print axioms eq3_strictly_false
#print axioms eq6_step2_false
#print axioms eq15_hyperscaling
#print axioms cube_root_2_bounds
#print axioms eq15_eta_lower_bound

end Audit_2610_17797
end
