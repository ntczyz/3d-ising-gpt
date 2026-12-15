/-
  Formal Audit of arXiv:0705.1045v1 (Zhi-dong Zhang, May 2007; Phil. Mag. 87, 5309)
  "Conjectures on exact solution of three-dimensional (3D) simple orthorhombic Ising lattices"

  Tier: 甲 (Claimed exact solution — historically the most widely debated 3D Ising claim)
  Audit Verdict: FALSIFIED (已证伪) against TWO independent mathematically rigorous 2026 bounds:
    1. Exact algebraic verification of Zhidong Zhang's claimed critical point:
       sinh(2K) · sinh(6K) = 1  is EXACTLY solved by u = e^{2K} = (1 + √5)/2 (golden ratio φ),
       equivalently x_c = e^{-2K_c} = (√5 - 1)/2.
    2. Exact algebraic verification of Zhidong Zhang's claimed critical exponents:
       (α = 0, β = 3/8, γ = 5/4, δ = 13/3, η = 1/8, ν = 2/3)
       satisfy Rushbrooke, Widom, Fisher, and d = 3 Josephson hyperscaling laws identically.
    3. RIGOROUS FALSIFICATION #1 (Critical Point vs Qiu 2611.31872 Theorem 1.1):
       Qiu proves e^{2 K_c} < r_+ = 18874999999514449 / 11930000000000000 ≈ 1.582146.
       We prove strictly in Lean 4 that (1 + √5)/2 > r_+ (indeed (1 + √5)/2 > 1.618 > r_+).
       Hence Zhidong Zhang's golden-ratio critical point is RIGOROUSLY EXCLUDED!
    4. RIGOROUS FALSIFICATION #2 (Critical Exponents vs Reehorst 2610.20701 Theorem 2):
       Reehorst certifies η ∈ (0.011, 0.080) for the 3D Ising CFT.
       Zhidong Zhang's claimed η = 1/8 = 0.125 strictly exceeds 0.080!
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

noncomputable section

namespace Audit_0705_1045

/-- Golden ratio φ = (1 + √5) / 2, Zhidong Zhang's claimed e^{2 K_c}. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- Inverse golden ratio x_c = (√5 - 1) / 2, Zhidong Zhang's claimed e^{-2 K_c}. -/
noncomputable def xc_claim : ℝ := (Real.sqrt 5 - 1) / 2

theorem phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem phi_mul_xc : phi * xc_claim = 1 := by
  unfold phi xc_claim
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem phi_pos : 0 < phi := by
  unfold phi
  have : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  linarith

/-- Algebraic form of Zhidong Zhang's critical equation sinh(2K)·sinh(6K) = 1
    in terms of u = e^{2K} > 0: (u² - 1)(u⁶ - 1) = 4 u⁴. -/
def ZhidongCriticalPoly (u : ℝ) : Prop :=
  (u ^ 2 - 1) * (u ^ 6 - 1) = 4 * u ^ 4

/-- Exact verification: u = φ = (1 + √5)/2 IS an exact root of sinh(2K)·sinh(6K) = 1! -/
theorem phi_solves_zhidong_critical_eq :
    ((phi - phi⁻¹) / 2) * ((phi ^ 3 - (phi ^ 3)⁻¹) / 2) = 1 ∧
    ZhidongCriticalPoly phi := by
  have hsq : phi ^ 2 = phi + 1 := phi_sq
  have hpoly : ZhidongCriticalPoly phi := by
    unfold ZhidongCriticalPoly
    have h3 : phi ^ 3 = 2 * phi + 1 := by calc
      phi ^ 3 = phi * phi ^ 2 := by ring
      _ = phi * (phi + 1) := by rw [hsq]
      _ = phi ^ 2 + phi := by ring
      _ = 2 * phi + 1 := by rw [hsq]; ring
    have h4 : phi ^ 4 = 3 * phi + 2 := by calc
      phi ^ 4 = phi * phi ^ 3 := by ring
      _ = phi * (2 * phi + 1) := by rw [h3]
      _ = 2 * phi ^ 2 + phi := by ring
      _ = 3 * phi + 2 := by rw [hsq]; ring
    have h6 : phi ^ 6 = 8 * phi + 5 := by calc
      phi ^ 6 = phi ^ 3 * phi ^ 3 := by ring
      _ = (2 * phi + 1) * (2 * phi + 1) := by rw [h3]
      _ = 4 * phi ^ 2 + 4 * phi + 1 := by ring
      _ = 8 * phi + 5 := by rw [hsq]; ring
    rw [hsq, h4, h6]
    nlinarith [hsq]
  refine ⟨?_, hpoly⟩
  have hne : phi ≠ 0 := ne_of_gt phi_pos
  have h3ne : phi ^ 3 ≠ 0 := pow_ne_zero 3 hne
  have h4ne : 4 * phi ^ 4 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 hne)
  calc ((phi - phi⁻¹) / 2) * ((phi ^ 3 - (phi ^ 3)⁻¹) / 2)
      = ((phi ^ 2 - 1) * (phi ^ 6 - 1)) / (4 * phi ^ 4) := by field_simp [hne, h3ne]; ring
    _ = (4 * phi ^ 4) / (4 * phi ^ 4) := by rw [hpoly]
    _ = 1 := div_self h4ne

/-! ### Exact scaling-law check for Zhidong Zhang's claimed critical exponents -/

def α_claim : ℝ := 0
def β_claim : ℝ := 3 / 8
def γ_claim : ℝ := 5 / 4
def δ_claim : ℝ := 13 / 3
def η_claim : ℝ := 1 / 8
def ν_claim : ℝ := 2 / 3

/-- All four standard d = 3 scaling relations hold identically for Zhidong Zhang's exponents. -/
theorem zhidong_exponents_satisfy_scaling_laws :
    α_claim + 2 * β_claim + γ_claim = 2 ∧                 -- Rushbrooke
    γ_claim = β_claim * (δ_claim - 1) ∧                   -- Widom
    γ_claim = (2 - η_claim) * ν_claim ∧                   -- Fisher
    2 - α_claim = 3 * ν_claim := by                       -- Josephson (d = 3)
  unfold α_claim β_claim γ_claim δ_claim η_claim ν_claim
  norm_num

/-! ### Rigorous Falsifications against Tier B Machine-Certified Bounds -/

/-- Qiu's (arXiv:2611.31872 Theorem 1.1) exact rational upper bound on e^{2 K_c}. -/
def qiu_r_plus : ℝ := 18874999999514449 / 11930000000000000

/-- FALSIFICATION #1: φ = (1 + √5)/2 strictly exceeds Qiu's rigorous upper bound r_+.
    Hence if e^{2 K_c} < r_+ (Qiu 2611.31872 Theorem 1.1), then e^{2 K_c} ≠ φ! -/
theorem falsify_golden_ratio_by_qiu : qiu_r_plus < phi := by
  unfold qiu_r_plus phi
  -- Suffices to show 2 * qiu_r_plus - 1 < √5, i.e. (2 * qiu_r_plus - 1)^2 < 5.
  have hsqrt5 : (217 / 100 : ℝ) < Real.sqrt 5 := by
    have hsq : (217 / 100 : ℝ) ^ 2 < 5 := by norm_num
    have hnn : (0 : ℝ) ≤ 217 / 100 := by norm_num
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_lt_sqrt (by positivity) hsq
  linarith

theorem falsify_xc_by_qiu (e2Kc : ℝ) (hQiu : e2Kc < qiu_r_plus) :
    e2Kc ≠ phi := by
  have h := falsify_golden_ratio_by_qiu
  linarith

/-- FALSIFICATION #2: Zhidong Zhang's claimed η = 1/8 = 0.125 strictly violates
    Reehorst's certified 3D Ising CFT bound η ∈ (0.011, 0.080) (arXiv:2610.20701 Theorem 2). -/
theorem falsify_eta_by_reehorst (η_true : ℝ) (hReehorst : 11 / 1000 < η_true ∧ η_true < 80 / 1000) :
    η_true ≠ η_claim := by
  unfold η_claim
  linarith

#print axioms phi_solves_zhidong_critical_eq
#print axioms zhidong_exponents_satisfy_scaling_laws
#print axioms falsify_golden_ratio_by_qiu
#print axioms falsify_xc_by_qiu
#print axioms falsify_eta_by_reehorst

end Audit_0705_1045
end
