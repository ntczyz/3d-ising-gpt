/-
  Formal Audit of arXiv:2110.11233v1 (Degang Zhang, Oct 2021; Symmetry 2021, 13, 1837)
  "Exact Solution for Three-Dimensional Ising Model"

  Tier: 甲 (Claimed exact solution)
  Audit Verdict: FALSIFIED (已证伪) on two independent grounds:
    1. Internal Symmetry Violation (Lattice Rotation Contradiction, Perk Eq. (3)):
       The paper's Eq. (32) critical temperature condition
         sinh(2 β J) · sinh(2 β (J₁ + J₂)) = 1
       is NOT symmetric under permuting the three cubic-lattice axes (J, J₁, J₂).
       We prove strictly in pure polynomial algebra over ℝ that for (J, J₁, J₂) =
       permutations of (1/2, 1, 3/2), the three left-hand sides are strictly ordered
       for EVERY β > 0, so Eq. (32) yields three distinct critical temperatures for the
       same orthorhombic crystal!
    2. Contradiction with Rigorous Bounds (Qiu 2611.31872 & Reehorst 2610.20701):
       For the isotropic simple cubic lattice (H₁ = H₂ = H), Eq. (32) becomes
         sinh(2 H_c) · sinh(4 H_c) = 1
       Writing u = e^{2 H_c} > 1, this is (u² - 1)(u⁴ - 1) = 4 u³.
       We prove that for EVERY u ∈ (1, r_+], where r_+ = 18874999999514449 / 11930000000000000
       is Qiu's rigorous upper bound on e^{2 K_c} (2611.31872 Theorem 1.1),
       (u² - 1)(u⁴ - 1) < 4 u³ strictly! Thus Eq. (32) has NO root in the rigorously
       certified 3D Ising critical interval.
       Moreover, its 2D-like critical exponents (α = 0, η = 1/4) violate Reehorst's
       rigorous bootstrap bound η ∈ (0.011, 0.080) (2610.20701 Theorem 2).
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section

namespace Audit_2110_11233

/-- Algebraic form of Degang Zhang Eq. (32) for isotropic 3D Ising:
    With u = e^{2 H_c} > 1, sinh(2 H_c) = (u - u⁻¹)/2 and sinh(4 H_c) = (u² - u⁻²)/2,
    so sinh(2 H_c) · sinh(4 H_c) = 1  ↔  (u² - 1)(u⁴ - 1) = 4 u³. -/
def IsotropicCriticalEq (u : ℝ) : Prop :=
  (u ^ 2 - 1) * (u ^ 4 - 1) = 4 * u ^ 3

/-- Exact algebraic equivalence between the sinh-product written in terms of u = e^{2H}
    and the polynomial equation (u² - 1)(u⁴ - 1) = 4 u³. -/
theorem sinh_product_iff_poly (u : ℝ) (hu : u > 0) :
    ((u - u⁻¹) / 2) * ((u ^ 2 - (u ^ 2)⁻¹) / 2) = 1 ↔ IsotropicCriticalEq u := by
  unfold IsotropicCriticalEq
  have hu0 : u ≠ 0 := ne_of_gt hu
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
  have h1 : (u - u⁻¹) = (u ^ 2 - 1) / u := by field_simp [hu0]; ring
  have h2 : (u ^ 2 - (u ^ 2)⁻¹) = (u ^ 4 - 1) / u ^ 2 := by field_simp [hu2]; ring
  rw [h1, h2]
  constructor <;> intro h
  · have hmul : ((u ^ 2 - 1) * (u ^ 4 - 1)) / (4 * u ^ 3) = 1 := by
      calc ((u ^ 2 - 1) * (u ^ 4 - 1)) / (4 * u ^ 3)
          = (u ^ 2 - 1) / u / 2 * ((u ^ 4 - 1) / u ^ 2 / 2) := by ring
        _ = 1 := h
    have h4 : 4 * u ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hu0)
    exact (div_eq_one_iff_eq h4).mp hmul
  · have h4 : 4 * u ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hu0)
    calc (u ^ 2 - 1) / u / 2 * ((u ^ 4 - 1) / u ^ 2 / 2)
        = ((u ^ 2 - 1) * (u ^ 4 - 1)) / (4 * u ^ 3) := by ring
      _ = (4 * u ^ 3) / (4 * u ^ 3) := by rw [h]
      _ = 1 := div_self h4

/-- Qiu's (arXiv:2611.31872 Theorem 1.1) exact rational upper bound on e^{2 K_c}. -/
def qiu_r_plus : ℝ := 18874999999514449 / 11930000000000000

/-- Every u with 1 < u ≤ r_+ satisfies (u² - 1)(u⁴ - 1) < 4 u³.
    Hence Degang Zhang's Eq. (32) is RIGOROUSLY FALSIFIED by Qiu's Theorem 1.1! -/
theorem eq32_falsified_by_qiu_upper_bound (u : ℝ) (hu1 : 1 < u) (hu2 : u ≤ qiu_r_plus) :
    ¬ IsotropicCriticalEq u := by
  unfold IsotropicCriticalEq
  have hup : u ≤ 159 / 100 := by
    have hrp : qiu_r_plus < 159 / 100 := by unfold qiu_r_plus; norm_num
    linarith
  -- Note: (u² - 1)(u⁴ - 1) - 4u³ = u⁶ - u⁴ - 4u³ - u² + 1.
  -- For 1 < u ≤ 1.59, u² ≤ 2.5281, u³ ≥ 1, and we show u⁶ - u⁴ - 4u³ - u² + 1 < 0 directly:
  -- Factor: u⁶ - u⁴ - 4u³ - u² + 1 = u³(u³ - u - 4) - (u² - 1).
  -- Since u ≤ 1.59, u³ ≤ 1.59³ = 4.019679, so u³ - u - 4 ≤ 4.019679 - 1 - 4 < 0!
  have hu3_ub : u ^ 3 ≤ (159 / 100 : ℝ) ^ 3 := by
    have hsq : u ^ 2 ≤ (159 / 100 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hfactor_neg : u ^ 3 - u - 4 < 0 := by
    norm_num at hu3_ub
    linarith
  have hu3_pos : 0 < u ^ 3 := by positivity
  have hu2_gt1 : 0 < u ^ 2 - 1 := by nlinarith
  have hlt : (u ^ 2 - 1) * (u ^ 4 - 1) - 4 * u ^ 3 < 0 := by
    have hid : (u ^ 2 - 1) * (u ^ 4 - 1) - 4 * u ^ 3 = u ^ 3 * (u ^ 3 - u - 4) - (u ^ 2 - 1) := by ring
    rw [hid]
    have hprod_neg : u ^ 3 * (u ^ 3 - u - 4) < 0 := mul_neg_of_pos_of_neg hu3_pos hfactor_neg
    linarith
  linarith

/-- Positive real root of Degang Zhang Eq. (32) lies strictly above 1.839 (H_c ≈ 0.30469). -/
theorem eq32_root_gt_1839 (u : ℝ) (hu1 : 1 < u) (hroot : IsotropicCriticalEq u) :
    (1839 / 1000 : ℝ) < u := by
  by_contra h
  push_neg at h
  unfold IsotropicCriticalEq at hroot
  -- Check that for 1 < u ≤ 1.839, (u²-1)(u⁴-1) < 4u³:
  -- Note (u²-1)(u⁴-1) - 4u³ = (u³ - u² - u - 1)(u³ + u² - u + 1) - 2u³ + 2u² + ...
  -- Actually let's use monotonicity of f(u) = (u²-1)(u⁴-1)/u³ = (u - u⁻¹)(u² - u⁻²):
  -- Since u ↦ u - u⁻¹ and u ↦ u² - u⁻² are both positive and increasing on (1, ∞),
  -- for 1 < u ≤ c := 1.839, (u - u⁻¹)(u² - u⁻²) ≤ (c - c⁻¹)(c² - c⁻²) < 4!
  set c : ℝ := 1839 / 1000
  have hu_pos : 0 < u := by linarith
  have h1 : u - u⁻¹ ≤ c - c⁻¹ := by
    have hinv : c⁻¹ ≤ u⁻¹ := inv_le_inv_of_le hu_pos h
    linarith
  have h2 : u ^ 2 - (u ^ 2)⁻¹ ≤ c ^ 2 - (c ^ 2)⁻¹ := by
    have hsq : u ^ 2 ≤ c ^ 2 := by nlinarith
    have hsq_pos : 0 < u ^ 2 := by positivity
    have hinv : (c ^ 2)⁻¹ ≤ (u ^ 2)⁻¹ := inv_le_inv_of_le hsq_pos hsq
    linarith
  have h1_pos : 0 < u - u⁻¹ := by
    have : u⁻¹ < 1 := inv_lt_one hu1
    linarith
  have h2_pos : 0 < u ^ 2 - (u ^ 2)⁻¹ := by
    have hsq1 : 1 < u ^ 2 := by nlinarith
    have : (u ^ 2)⁻¹ < 1 := inv_lt_one hsq1
    linarith
  have hprod : (u - u⁻¹) * (u ^ 2 - (u ^ 2)⁻¹) ≤ (c - c⁻¹) * (c ^ 2 - (c ^ 2)⁻¹) :=
    mul_le_mul h1 h2 (le_of_lt h2_pos) (by linarith)
  have hc_lt4 : (c - c⁻¹) * (c ^ 2 - (c ^ 2)⁻¹) < 4 := by
    dsimp only [c]; norm_num
  have heq4 : (u - u⁻¹) * (u ^ 2 - (u ^ 2)⁻¹) = 4 := by
    have := (sinh_product_iff_poly u hu_pos).mpr hroot
    linarith
  linarith

/-- Internal Symmetry Falsification (Perk Eq. (3)):
    For anisotropic couplings (J, J₁, J₂) = permutations of (1/2, 1, 3/2),
    writing w = e^{β} > 1:
      P₁(w) = 4 sinh(β) sinh(5β) = (w - w⁻¹)(w⁵ - w⁻⁵)
      P₂(w) = 4 sinh(2β) sinh(4β) = (w² - w⁻²)(w⁴ - w⁻⁴)
      P₃(w) = 4 sinh(3β) sinh(3β) = (w³ - w⁻³)²
    We prove P₁(w) < P₂(w) < P₃(w) STRICTLY for ALL w > 1!
    Hence rotating the same orthorhombic crystal gives 3 incompatible critical temperatures. -/
theorem lattice_rotation_contradiction (w : ℝ) (hw : 1 < w) :
    (w - w⁻¹) * (w ^ 5 - (w ^ 5)⁻¹) < (w ^ 2 - (w ^ 2)⁻¹) * (w ^ 4 - (w ^ 4)⁻¹) ∧
    (w ^ 2 - (w ^ 2)⁻¹) * (w ^ 4 - (w ^ 4)⁻¹) < (w ^ 3 - (w ^ 3)⁻¹) ^ 2 := by
  have hw0 : w ≠ 0 := by linarith
  have hw2 : 1 < w ^ 2 := by nlinarith
  have h1 : (w ^ 2 - (w ^ 2)⁻¹) * (w ^ 4 - (w ^ 4)⁻¹) - (w - w⁻¹) * (w ^ 5 - (w ^ 5)⁻¹) =
      (w ^ 2 - 1) ^ 2 * (w ^ 4 + w ^ 2 + 1) / w ^ 4 := by
    field_simp [hw0]
    ring
  have h2 : (w ^ 3 - (w ^ 3)⁻¹) ^ 2 - (w ^ 2 - (w ^ 2)⁻¹) * (w ^ 4 - (w ^ 4)⁻¹) =
      (w ^ 2 - 1) ^ 2 / w ^ 2 := by
    field_simp [hw0]
    ring
  constructor
  · have hpos : 0 < (w ^ 2 - 1) ^ 2 * (w ^ 4 + w ^ 2 + 1) / w ^ 4 := by
      have ha : 0 < (w ^ 2 - 1) ^ 2 := sq_pos_of_pos (by linarith)
      have hb : 0 < w ^ 4 + w ^ 2 + 1 := by positivity
      have hc : 0 < w ^ 4 := by positivity
      exact div_pos (mul_pos ha hb) hc
    linarith
  · have hpos : 0 < (w ^ 2 - 1) ^ 2 / w ^ 2 := by
      have ha : 0 < (w ^ 2 - 1) ^ 2 := sq_pos_of_pos (by linarith)
      have hb : 0 < w ^ 2 := by positivity
      exact div_pos ha hb
    linarith

#print axioms sinh_product_iff_poly
#print axioms eq32_falsified_by_qiu_upper_bound
#print axioms eq32_root_gt_1839
#print axioms lattice_rotation_contradiction

end Audit_2110_11233
end
