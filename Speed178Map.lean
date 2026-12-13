import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Speed178
noncomputable section
def U (t : ℝ) := t*(1-t^2)^2
def L (t : ℝ) := U t/(1+3*t^2)^2
def overlap (t y : ℝ) (b : ℕ) := L y ≤ U t ^ b ∧ L t ^ b ≤ U y

theorem lower {t : ℝ} (p : 0<t) : t*(1-8*t^2) ≤ L t := by
  rw [L,le_div_iff (by positivity),U]
  linarith only [show 0 ≤ 40*t^5+72*t^7 by positivity]

theorem half {t : ℝ} (p : 0<t) (h : t≤1/4) : t/2 ≤ L t := by
  refine le_trans ?_ (lower p)
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left p.le h 2) p.le]

theorem upper {t : ℝ} (p : 0<t) (h : t≤1/4) : U t ≤ t := by
  have h1 : (1-t^2)^2 ≤ 1 := by nlinarith [pow_le_pow_left p.le h 2]
  exact mul_le_of_le_one_right p.le h1

theorem window {t y : ℝ} {b : ℕ} (p : 0<t) (h : t≤1/4)
    (q : 0<y) (k : y≤1/4) (hb : 3≤b) (e : overlap t y b) :
    (t/2)^b ≤ y ∧ y < t^b := by
  constructor
  · exact (pow_le_pow_left (by positivity) (half p h) b).trans (e.2.trans (upper q k))
  have u : 0 ≤ U t := mul_nonneg p.le (sq_nonneg _)
  have yy : y/2 ≤ t^3 := calc
    y/2 ≤ U t ^ b := (half q k).trans e.1
    _ ≤ t^b := pow_le_pow_left u (upper p h) b
    _ ≤ t^3 := pow_le_pow_of_le_one p.le (by linarith) hb
  have sy : y ≤ t/8 := by
    linarith only [yy,mul_le_mul_of_nonneg_left (pow_le_pow_left p.le h 2) p.le]
  have d : 1-t^2 < 1-8*y^2 := by nlinarith [pow_le_pow_left q.le sy 2]
  have z : 0 < 1-t^2 := by nlinarith [pow_le_pow_left p.le h 2]
  have m : (1-t^2)^(2*b) ≤ 1-t^2 := by
    simpa using pow_le_pow_of_le_one z.le (sub_le_self 1 (sq_nonneg t))
      (show 1≤2*b by omega)
  apply lt_of_mul_lt_mul_right _ z.le
  calc
    y*(1-t^2) < y*(1-8*y^2) := mul_lt_mul_of_pos_left d q
    _ ≤ U t ^ b := (lower q).trans e.1
    _ = t^b*(1-t^2)^(2*b) := by rw [U,mul_pow,pow_mul]
    _ ≤ t^b*(1-t^2) := mul_le_mul_of_nonneg_left m (pow_nonneg p.le _)

theorem no_block {t y M : ℝ} {b l : ℕ} (p : 0<t) (h : t≤1/4)
    (q : 0<y) (k : y≤1/4) (hb : 3≤b) (pm : 0≤M)
    (tiny : M*t < (1/2:ℝ)^b) (short : t^l ≤ y) (many : y ≤ M*t^l) :
    ¬ overlap t y b := by
  intro e
  obtain ⟨lo,hi⟩ := window p h q k hb e
  by_cases i : l≤b
  · exact (not_le_of_gt hi) ((pow_le_pow_of_le_one p.le (by linarith) i).trans short)
  apply not_lt_of_ge lo
  calc
    y ≤ M*t^l := many
    _ ≤ M*t^(b+1) := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one p.le (by linarith) (show b+1≤l by omega)) pm
    _ = M*t*t^b := by rw [pow_succ]; ring
    _ < (1/2:ℝ)^b*t^b := mul_lt_mul_of_pos_right tiny (by positivity)
    _ = (t/2)^b := by rw [←mul_pow]; congr 1; ring

#print axioms lower
#print axioms window
#print axioms no_block
end
end Speed178
