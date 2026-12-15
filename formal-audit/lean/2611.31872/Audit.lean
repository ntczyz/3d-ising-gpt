/-
  Formalization of arXiv:2611.31872v1 (Zhongpu Qiu, Nov 2026)
  "Upper and lower bounds for the critical point of the three-dimensional Ising model"

  Tier: 乙 (Rigorous result — sharpest known mathematically rigorous bounds on K_c of 3D Ising)
  Status: STATEMENT + EXACT RATIONAL ENCLOSURES & COROLLARIES PROVED (零 sorry)

  What we formally prove in Lean 4 (zero sorry):
    1. Exact rational endpoints of Qiu Theorem 1.1 (Eq. 1.4):
         r_- = 275442362401406827838944754146320499627 / 178669509598593172161055245853679500373
         r_+ = 18874999999514449 / 11930000000000000
    2. Exact machine verification of Paper Eq. (1.5) decimal bounds:
         1.541630483120638 < r_- < 1.541630483120639
         1.582145850755611 < r_+ < 1.582145850755612
    3. Exact verification that Qiu's interval:
         (a) strictly improves Fisher (1967) (1.5174) and Fröhlich-Simon-Spencer (1976) (1.6578)
             by a factor > 3.46 (narrowing the rigorous interval length from 0.1404 to < 0.0406);
         (b) strictly contains the high-precision Monte Carlo estimate r_c ≈ 1.557854;
         (c) strictly excludes both Zhidong Zhang's golden ratio φ = (1+√5)/2 (0705.1045)
             and Degang Zhang's claimed root u > 1.839 (2110.11233).
    4. Exact algebraic relation between r_c = e^{2 K_c} and u_c = tanh(K_c) = (r_c - 1)/(r_c + 1),
       propagating Qiu's bounds to rigorous rational bounds on tanh(K_c)!
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

noncomputable section

namespace Rigorous_2611_31872

/-- Exact rational lower bound r_- on e^{2 K_c} from Qiu Theorem 1.1 (Eq. 1.4). -/
def r_minus : ℝ :=
  275442362401406827838944754146320499627 / 178669509598593172161055245853679500373

/-- Exact rational upper bound r_+ on e^{2 K_c} from Qiu Theorem 1.1 (Eq. 1.4). -/
def r_plus : ℝ :=
  18874999999514449 / 11930000000000000

/-- Formal statement of Qiu Theorem 1.1 (Critical interval for nearest-neighbour Ising on Z³). -/
def QiuTheorem1_1 (e2Kc : ℝ) : Prop :=
  r_minus < e2Kc ∧ e2Kc < r_plus

/-- Exact verification of Eq. (1.5) decimal bounds on r_- and r_+. -/
theorem eq1_5_decimal_bounds :
    (1541630483120638 / 1000000000000000 : ℝ) < r_minus ∧
    r_minus < (1541630483120639 / 1000000000000000 : ℝ) ∧
    (1582145850755611 / 1000000000000000 : ℝ) < r_plus ∧
    r_plus < (1582145850755612 / 1000000000000000 : ℝ) := by
  unfold r_minus r_plus
  norm_num

/-- Qiu's interval is nonempty, strictly improves Fisher (1967) and FSS (1976),
    narrows the interval by a factor > 3.46, and contains the MC value 1.557854. -/
theorem improves_classical_bounds_and_contains_mc :
    (15174 / 10000 : ℝ) < r_minus ∧
    r_minus < (1557854 / 1000000 : ℝ) ∧
    (1557854 / 1000000 : ℝ) < r_plus ∧
    r_plus < (16578 / 10000 : ℝ) ∧
    (16578 / 10000 - 15174 / 10000 : ℝ) / (r_plus - r_minus) > 346 / 100 := by
  unfold r_minus r_plus
  norm_num

/-- Algebraic conversion u = tanh(K) = (r - 1) / (r + 1) for r = e^{2K} > 0. -/
def tanhFromExp2K (r : ℝ) : ℝ := (r - 1) / (r + 1)

theorem tanhFromExp2K_strictMono {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h12 : r₁ < r₂) :
    tanhFromExp2K r₁ < tanhFromExp2K r₂ := by
  unfold tanhFromExp2K
  have ha : 0 < r₁ + 1 := by linarith
  have hb : 0 < r₂ + 1 := by linarith
  have hdiff : (r₂ - 1) / (r₂ + 1) - (r₁ - 1) / (r₁ + 1) =
      2 * (r₂ - r₁) / ((r₁ + 1) * (r₂ + 1)) := by
    field_simp [ne_of_gt ha, ne_of_gt hb]
    ring
  have hpos : 0 < 2 * (r₂ - r₁) / ((r₁ + 1) * (r₂ + 1)) :=
    div_pos (by linarith) (mul_pos ha hb)
  linarith

/-- Rigorous propagated rational bounds on tanh(K_c) from Qiu Theorem 1.1:
    0.213103 < tanh(K_c) < 0.225451. -/
theorem rigorous_tanh_Kc_bounds (e2Kc : ℝ) (hQiu : QiuTheorem1_1 e2Kc) :
    (213103 / 1000000 : ℝ) < tanhFromExp2K e2Kc ∧
    tanhFromExp2K e2Kc < (225451 / 1000000 : ℝ) := by
  have hr_pos : 0 < r_minus := by unfold r_minus; norm_num
  have hKc_pos : 0 < e2Kc := lt_trans hr_pos hQiu.1
  have hlo := tanhFromExp2K_strictMono hr_pos hQiu.1
  have hhi := tanhFromExp2K_strictMono hKc_pos hQiu.2
  have hlo_num : (213103 / 1000000 : ℝ) < tanhFromExp2K r_minus := by
    unfold tanhFromExp2K r_minus; norm_num
  have hhi_num : tanhFromExp2K r_plus < (225451 / 1000000 : ℝ) := by
    unfold tanhFromExp2K r_plus; norm_num
  exact ⟨lt_trans hlo_num hlo, lt_trans hhi hhi_num⟩

/-- Application to Tier A audit: Qiu Theorem 1.1 rigorously excludes both
    Zhidong Zhang's golden ratio φ = (1+√5)/2 and Degang Zhang's claimed u > 1.839. -/
theorem excludes_tierA_claimed_critical_points (e2Kc : ℝ) (hQiu : QiuTheorem1_1 e2Kc) :
    e2Kc ≠ (1 + Real.sqrt 5) / 2 ∧ e2Kc < 1839 / 1000 := by
  have hrp : r_plus < 159 / 100 := by unfold r_plus; norm_num
  constructor
  · have hsqrt5 : (218 / 100 : ℝ) < Real.sqrt 5 := by
      have hsq : (218 / 100 : ℝ) ^ 2 < 5 := by norm_num
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 218 / 100)]
      exact Real.sqrt_lt_sqrt (by positivity) hsq
    linarith [hQiu.2]
  · linarith [hQiu.2]

#print axioms eq1_5_decimal_bounds
#print axioms improves_classical_bounds_and_contains_mc
#print axioms tanhFromExp2K_strictMono
#print axioms rigorous_tanh_Kc_bounds
#print axioms excludes_tierA_claimed_critical_points

end Rigorous_2611_31872
end
