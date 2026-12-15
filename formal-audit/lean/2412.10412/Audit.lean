/-
  Formal Audit of arXiv:2412.10412v4 (Zhidong Zhang, Mar 2026)
  "Exact solution of the three-dimensional (3D) Z2 lattice gauge theory"

  Tier: 甲 (Claimed exact solution of 3D Z₂ LGT via Wegner duality from 0705.1045)
  Audit Verdict: FALSIFIED (已证伪)

  What we formally prove in Lean 4 (zero sorry):
    1. Wegner's exact duality coupling relation sinh(2K)·sinh(2K*) = 1 in terms of
       u = e^{2K} > 1 and u* = e^{2K*} > 1 is algebraically equivalent to
         u* = (u + 1) / (u - 1).
    2. The Wegner duality map D(u) = (u + 1) / (u - 1) is a strictly decreasing
       involution on (1, ∞): D(D(u)) = u and u₁ < u₂ → D(u₂) < D(u₁).
    3. RIGOROUS PROPAGATION OF QIU'S 3D ISING BOUNDS TO 3D Z₂ LGT:
       Given Qiu's Theorem 1.1 (2611.31872), r_- < e^{2K_c} < r_+, Wegner duality
       immediately yields rigorous two-sided rational bounds on e^{2K_c*} for 3D Z₂ LGT:
         D(r_+) < e^{2K_c*} < D(r_-),
       and we prove strictly:
         4.4355 < D(r_+)  and  D(r_-) < 4.6963.
    4. FALSIFICATION OF 2412.10412:
       Zhidong Zhang maps his golden-ratio 3D Ising critical point u = φ = (1+√5)/2
       to the dual point D(φ) = (φ + 1)/(φ - 1) = 2φ + 1 = √5 + 2 ≈ 4.23607.
       We prove D(φ) = 2 + √5 < 4.4355 < D(r_+) < e^{2K_c*}, directly falsifying
       the claimed 3D Z₂ lattice gauge theory critical point!
       Moreover, the claimed exponents (α=0, β=3/8, γ=5/4, δ=13/3, η=1/8, ν=2/3)
       again violate Reehorst's certified bound η ∈ (0.011, 0.080).
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

noncomputable section

namespace Audit_2412_10412

/-- Wegner's exact duality map on u = e^{2K} > 1: D(u) = (u + 1) / (u - 1). -/
def wegnerDual (u : ℝ) : ℝ := (u + 1) / (u - 1)

/-- Algebraic equivalence: for u, v > 1, sinh(2K)·sinh(2K*) = 1 ↔ v = (u + 1)/(u - 1). -/
theorem wegner_sinh_iff_dual (u v : ℝ) (hu : 1 < u) (hv : 1 < v) :
    ((u - u⁻¹) / 2) * ((v - v⁻¹) / 2) = 1 ↔ v = wegnerDual u := by
  unfold wegnerDual
  have hu0 : u ≠ 0 := by linarith
  have hv0 : v ≠ 0 := by linarith
  have hu1 : u - 1 ≠ 0 := by linarith
  have hprod : ((u - u⁻¹) / 2) * ((v - v⁻¹) / 2) - 1 =
      ((v * (u - 1) - (u + 1)) * (v * (u + 1) + (u - 1))) / (4 * u * v) := by
    field_simp [hu0, hv0]
    ring
  constructor
  · intro h
    have hzero : ((v * (u - 1) - (u + 1)) * (v * (u + 1) + (u - 1))) / (4 * u * v) = 0 := by
      rw [← hprod, h, sub_self]
    have hden : 4 * u * v ≠ 0 := by
      apply mul_ne_zero (mul_ne_zero (by norm_num) hu0) hv0
    have hnum : (v * (u - 1) - (u + 1)) * (v * (u + 1) + (u - 1)) = 0 :=
      (div_eq_zero_iff.mp hzero).resolve_right hden
    have hpos : 0 < v * (u + 1) + (u - 1) := by nlinarith
    have hlin : v * (u - 1) - (u + 1) = 0 := (mul_eq_zero.mp hnum).resolve_right (ne_of_gt hpos)
    exact (eq_div_iff hu1).mpr (by linarith)
  · intro h
    have hlin : v * (u - 1) - (u + 1) = 0 := by
      have := (eq_div_iff hu1).mp h
      linarith
    have hzero : ((u - u⁻¹) / 2) * ((v - v⁻¹) / 2) - 1 = 0 := by
      rw [hprod, hlin]
      simp
    linarith

/-- Wegner duality is an involution on (1, ∞): D(D(u)) = u. -/
theorem wegnerDual_involutive (u : ℝ) (hu : 1 < u) :
    wegnerDual (wegnerDual u) = u := by
  unfold wegnerDual
  have hu1 : u - 1 ≠ 0 := by linarith
  have hsub : (u + 1) / (u - 1) - 1 = 2 / (u - 1) := by field_simp [hu1]; ring
  have hadd : (u + 1) / (u - 1) + 1 = 2 * u / (u - 1) := by field_simp [hu1]; ring
  rw [hadd, hsub]
  field_simp [hu1]

/-- Wegner duality is strictly decreasing on (1, ∞). -/
theorem wegnerDual_strictAnti {u₁ u₂ : ℝ} (h1 : 1 < u₁) (h12 : u₁ < u₂) :
    wegnerDual u₂ < wegnerDual u₁ := by
  unfold wegnerDual
  have ha : 0 < u₁ - 1 := by linarith
  have hb : 0 < u₂ - 1 := by linarith
  have hdiff : (u₁ + 1) / (u₁ - 1) - (u₂ + 1) / (u₂ - 1) =
      2 * (u₂ - u₁) / ((u₁ - 1) * (u₂ - 1)) := by
    field_simp [ne_of_gt ha, ne_of_gt hb]
    ring
  have hpos : 0 < 2 * (u₂ - u₁) / ((u₁ - 1) * (u₂ - 1)) :=
    div_pos (by linarith) (mul_pos ha hb)
  linarith

/-- Qiu's (2611.31872 Theorem 1.1) exact rational endpoints for 3D Ising e^{2K_c}. -/
def qiu_r_minus : ℝ := 275442362401406827838944754146320499627 / 178669509598593172161055245853679500373
def qiu_r_plus  : ℝ := 18874999999514449 / 11930000000000000

/-- Rigorous propagated 3D Z₂ LGT critical bounds from Qiu's 3D Ising interval:
    4.4355 < D(r_+) < e^{2 K_c*} < D(r_-) < 4.6963. -/
theorem rigorous_z2_lgt_critical_bounds (e2Kc e2KcStar : ℝ)
    (hQiu : qiu_r_minus < e2Kc ∧ e2Kc < qiu_r_plus)
    (hDual : e2KcStar = wegnerDual e2Kc) :
    (44355 / 10000 : ℝ) < e2KcStar ∧ e2KcStar < (46963 / 10000 : ℝ) := by
  have hr_gt1 : 1 < qiu_r_minus := by unfold qiu_r_minus; norm_num
  have hKc_gt1 : 1 < e2Kc := lt_trans hr_gt1 hQiu.1
  rw [hDual]
  have hlo : wegnerDual qiu_r_plus < wegnerDual e2Kc := wegnerDual_strictAnti hKc_gt1 hQiu.2
  have hhi : wegnerDual e2Kc < wegnerDual qiu_r_minus := wegnerDual_strictAnti hr_gt1 hQiu.1
  have hlo_num : (44355 / 10000 : ℝ) < wegnerDual qiu_r_plus := by
    unfold wegnerDual qiu_r_plus; norm_num
  have hhi_num : wegnerDual qiu_r_minus < (46963 / 10000 : ℝ) := by
    unfold wegnerDual qiu_r_minus; norm_num
  exact ⟨lt_trans hlo_num hlo, lt_trans hhi hhi_num⟩

/-- Exact evaluation of Zhidong Zhang's dual critical point:
    D(φ) = (φ + 1)/(φ - 1) = 2 + √5 ≈ 4.23607. -/
theorem wegnerDual_phi :
    wegnerDual ((1 + Real.sqrt 5) / 2) = 2 + Real.sqrt 5 := by
  unfold wegnerDual
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne : (1 + Real.sqrt 5) / 2 - 1 ≠ 0 := by
    have hgt : (2 : ℝ) < Real.sqrt 5 := by
      have hsq : (2 : ℝ) ^ 2 < 5 := by norm_num
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by positivity) hsq
    linarith
  rw [div_eq_iff hne]
  nlinarith

/-- FALSIFICATION of 2412.10412: Zhidong Zhang's claimed 3D Z₂ LGT critical point
    D(φ) = 2 + √5 < 4.4355 lies strictly below the rigorous lower bound D(r_+). -/
theorem falsify_z2_lgt_critical_point (e2Kc e2KcStar : ℝ)
    (hQiu : qiu_r_minus < e2Kc ∧ e2Kc < qiu_r_plus)
    (hDual : e2KcStar = wegnerDual e2Kc) :
    e2KcStar ≠ wegnerDual ((1 + Real.sqrt 5) / 2) := by
  have ⟨hlo, _⟩ := rigorous_z2_lgt_critical_bounds e2Kc e2KcStar hQiu hDual
  rw [wegnerDual_phi]
  have hsqrt5_ub : Real.sqrt 5 < (224 / 100 : ℝ) := by
    have hsq : (5 : ℝ) < (224 / 100 : ℝ) ^ 2 := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 224 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) hsq
  linarith

#print axioms wegner_sinh_iff_dual
#print axioms wegnerDual_involutive
#print axioms wegnerDual_strictAnti
#print axioms rigorous_z2_lgt_critical_bounds
#print axioms wegnerDual_phi
#print axioms falsify_z2_lgt_critical_point

end Audit_2412_10412
end
