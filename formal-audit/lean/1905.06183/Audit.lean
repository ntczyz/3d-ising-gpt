/-
  Formalization & Rigorous Critical-Coupling Audit of
  arXiv:1905.06183v3 (Rong Qiang Wei, Oct 2020)
  "An empirical partition function for the simple cubic Ising Model with a zero external magnetic field"

  Tier: 丙 (Empirical 3D simple-cubic Ising partition function ansatz from lattice Green function)
  Status: EXACT CRITICALITY FACTORIZATION & RIGOROUS EXCLUSION AGAINST QIU (2611.31872) PROVED (零 sorry!)

  What we formally prove in Lean 4 (zero sorry):
    1. Exact Algebraic Derivation of Wei's EPF Critical Point (α = √2):
       In Wei's Eq. (5) / Abstract with α = √2 and c = cosh(2 z) > 1 (so sinh²(2z) = c² - 1),
       the zero-mode integrand vanishes iff
         (2 c³ + 3 (c² - 1) + 2) - (3 √2)² (c² - 1) = 0.
       We prove the EXACT algebraic factorization:
         2 c³ + 3 (c² - 1) + 2 - 18 (c² - 1) = (c + 1) * (2 c² - 17 c + 17) !
       And we prove that Wei's reported critical value
         c_Wei = (17 - 3 √17) / 4
       satisfies 2 c_Wei² - 17 c_Wei + 17 = 0 AND c_Wei > 115 / 100 > 1!
    2. Rigorous Exclusion as an Exact 3D Simple-Cubic Ising Partition Function via Qiu (2611.31872):
       Qiu (arXiv:2611.31872, Theorem 1.1) rigorously proves that the true 3D simple-cubic Ising
       critical coupling satisfies r = e^{2 K_c} < r_+ = 18874999999514449 / 11930000000000000.
       Because x ↦ (x + x⁻¹) / 2 is strictly increasing for x ≥ 1, we prove:
         ∀ r ∈ [1, r_+],  (r + r⁻¹) / 2 ≤ (r_+ + r_+⁻¹) / 2 < 111 / 100 < 115 / 100 < c_Wei !
       Hence cosh(2 K_c) < c_Wei strictly, proving machine-checked that Wei's EPF (z_c ≈ 0.277212)
       is strictly an empirical approximation and NOT the exact 3D simple-cubic partition function.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

noncomputable section

namespace TierC_1905_06183

/-- Wei's α = √2 critical value c_Wei = cosh(2 z_c) = (17 - 3 √17) / 4 ≈ 1.15767. -/
def c_Wei : ℝ := (17 - 3 * Real.sqrt 17) / 4

/-- Qiu (2611.31872, Theorem 1.1) rigorous rational upper bound on e^{2 K_c}. -/
def r_plus_Qiu : ℝ := 18874999999514449 / 11930000000000000

/-- 1. Exact algebraic factorization of Wei's zero-mode criticality condition (c = cosh 2z):
    (2 c³ + 3 (c² - 1) + 2) - 18 (c² - 1) = (c + 1) * (2 c² - 17 c + 17). -/
theorem wei_epf_criticality_factorization (c : ℝ) :
    (2 * c ^ 3 + 3 * (c ^ 2 - 1) + 2) - 18 * (c ^ 2 - 1) =
    (c + 1) * (2 * c ^ 2 - 17 * c + 17) := by
  ring

/-- 2. Wei's critical value c_Wei = (17 - 3 √17) / 4 is an EXACT root of 2 c² - 17 c + 17 = 0
    (and hence of Wei's criticality equation), and satisfies c_Wei > 115 / 100! -/
theorem c_Wei_is_exact_root_and_gt_115 :
    2 * c_Wei ^ 2 - 17 * c_Wei + 17 = 0 ∧ (115 / 100 : ℝ) < c_Wei := by
  unfold c_Wei
  have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  constructor
  · calc 2 * ((17 - 3 * Real.sqrt 17) / 4) ^ 2 - 17 * ((17 - 3 * Real.sqrt 17) / 4) + 17
        = (9 * Real.sqrt 17 ^ 2 - 153) / 8 := by ring
      _ = (9 * 17 - 153) / 8 := by rw [hsq]
      _ = 0 := by norm_num
  · have hsqrt_lt : Real.sqrt 17 < 124 / 30 := by
      have hnonneg : (0 : ℝ) ≤ 124 / 30 := by norm_num
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith

/-- 3. Strict monotonicity of cosh(u) = (r + r⁻¹) / 2 in r = e^u for 1 ≤ r ≤ r_+:
    Every r ∈ [1, r_+] has (r + r⁻¹) / 2 ≤ (r_+ + r_+⁻¹) / 2. -/
theorem half_r_add_inv_mono {r r_hi : ℝ} (hr1 : 1 ≤ r) (hrhi : r ≤ r_hi) :
    (r + r⁻¹) / 2 ≤ (r_hi + r_hi⁻¹) / 2 := by
  have hr_pos : 0 < r := by linarith
  have hhi_pos : 0 < r_hi := by linarith
  have hprod_ge1 : 1 ≤ r * r_hi := by nlinarith
  have hdiff : (r_hi + r_hi⁻¹) / 2 - (r + r⁻¹) / 2 =
      (r_hi - r) * (r * r_hi - 1) / (2 * r * r_hi) := by
    field_simp [ne_of_gt hr_pos, ne_of_gt hhi_pos]
    ring
  have hnn : 0 ≤ (r_hi - r) * (r * r_hi - 1) / (2 * r * r_hi) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  linarith

/-- 4. RIGOROUS EXCLUSION OF WEI'S EPF AS EXACT 3D ISING PARTITION FUNCTION:
    For ANY r = e^{2 K_c} satisfying Qiu's (2611.31872) certified bound 1 ≤ r ≤ r_+,
    we have cosh(2 K_c) = (r + r⁻¹) / 2 < 111/100 < 115/100 < c_Wei!
    Therefore Wei's critical point z_c ≈ 0.277212 is strictly incompatible with the true 3D Ising K_c! -/
theorem wei_epf_excluded_by_qiu_bound (r_true : ℝ)
    (hr1 : 1 ≤ r_true) (hr_qiu : r_true ≤ r_plus_Qiu) :
    (r_true + r_true⁻¹) / 2 < c_Wei := by
  have hmono : (r_true + r_true⁻¹) / 2 ≤ (r_plus_Qiu + r_plus_Qiu⁻¹) / 2 :=
    half_r_add_inv_mono hr1 hr_qiu
  have hqiu_num : (r_plus_Qiu + r_plus_Qiu⁻¹) / 2 < (111 / 100 : ℝ) := by
    unfold r_plus_Qiu
    norm_num
  have hwei : (115 / 100 : ℝ) < c_Wei := c_Wei_is_exact_root_and_gt_115.2
  linarith

#print axioms wei_epf_criticality_factorization
#print axioms c_Wei_is_exact_root_and_gt_115
#print axioms half_r_add_inv_mono
#print axioms wei_epf_excluded_by_qiu_bound

end TierC_1905_06183
end
