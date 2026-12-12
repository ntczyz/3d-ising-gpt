import Vacuum165Actual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Gate165 Classical
noncomputable section
namespace Vacuum165

section Algebra
variable {R : Type} [Field R] [CharZero R]

theorem cover_plus (t : R) : pos0 t ≠ 0 ∨ pos29 t ≠ 0 := by
  by_cases z : t=0
  · left; rw [z]; norm_num [pos0]
  by_cases h : 1-t^2=0
  · left
    have e := (sub_eq_zero.mp h).symm
    rw [pos0,show t^4=(t^2)^2 by ring,e]
    norm_num
  right
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ z)) (pow_ne_zero _ h)

theorem cover_minus (t : R) : neg0 t ≠ 0 ∨ neg29 t ≠ 0 := by
  by_cases z : t=0
  · left; rw [z]; norm_num [neg0]
  by_cases h : 1+t^2=0
  · left
    have e : t^2= -1 := by rw [eq_neg_iff_add_eq_zero,add_comm]; exact h
    rw [neg0,show t^4=(t^2)^2 by ring,e]
    norm_num
  right
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ z)) (pow_ne_zero _ h)
end Algebra

def scale (t : ℝ) := (1+t^2)^4

theorem plus_bound (t : ℝ) :
    (2/3)*scale t ≤ extension 1 t (nilState Port) := by
  rw [vac_plus,pos0,scale]
  have e := sq_nonneg ((1+t^2)*(5*t^2-1))
  nlinarith only [e]

theorem minus_open {t : ℝ} (h : t^2<1) :
    0 < extension (-1) t (nilState Port) := by
  rw [vac_minus,neg0]
  have b := sub_pos.mpr h
  positivity

theorem minus_small {t : ℝ} (h : t^2≤1/4) :
    (2/5)*scale t ≤ extension (-1) t (nilState Port) := by
  rw [vac_minus,neg0,scale]
  have h0 : 0 ≤ 1-4*t^2 := by linarith
  have e : 0 ≤ (1-4*t^2)*t^2 := mul_nonneg h0 (sq_nonneg t)
  have f : 0 ≤ (1-4*t^2)*t^4 := mul_nonneg h0 (by positivity)
  nlinarith only [h0,e,f,show 0 ≤ t^8 by positivity]

theorem minus_large {t : ℝ} (h : 1/4≤t^2) :
    (2/5)*scale t ≤ |extension (-1) t anchor| := by
  rw [pivot_minus,neg29,abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<4),
    abs_of_pos (by positivity : 0<1+t^2),scale]
  have u : (1/2:ℝ) ≤ |t| := by nlinarith [sq_abs t,abs_nonneg t]
  have a : 0 ≤ (1+t^2)^3 := by positivity
  have b : (2/5)*(1+t^2) ≤ 4*|t|^3 := by
    have e : 0 ≤ (|t|-1/2)*t^2 := mul_nonneg (by linarith) (sq_nonneg _)
    rw [pow_succ |t| 2,sq_abs]
    nlinarith
  nlinarith only [mul_le_mul_of_nonneg_right b a]

theorem real_chart (t : ℝ) :
    (2/5)*scale t ≤ extension 1 t (nilState Port) ∧
    ((2/5)*scale t ≤ extension (-1) t (nilState Port) ∨
      (2/5)*scale t ≤ |extension (-1) t anchor|) := by
  constructor
  · have h : 0 < scale t := by unfold scale; positivity
    linarith [plus_bound t]
  · rcases le_total (t^2) (1/4) with h|h
    · exact .inl (minus_small h)
    · exact .inr (minus_large h)

#print axioms cover_plus
#print axioms cover_minus
#print axioms minus_open
#print axioms real_chart
end Vacuum165

