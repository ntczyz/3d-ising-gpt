import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
namespace MomentBound129

-- a,b are the approximated masses of the two signs, A,B their exact masses.
theorem two_signs (a b A B r : ℝ) (ha : 0≤a) (hb : 0≤b) (hp : 0<a+b)
    (hr : 1≤r) (la : a≤A) (lb : b≤B) (ua : A≤r*a) (ub : B≤r*b) :
    |(A-B)/(A+B)-(a-b)/(a+b)| ≤ (r-1)/2 := by
  have hp' : 0<A+B := by linarith
  have hfactor : (A-B)/(A+B)-(a-b)/(a+b) =
      (2*(A*b-a*B))/((A+B)*(a+b)) := by
    field_simp; ring
  have dpos := mul_pos hp' hp
  have ds : (a+b)^2≤(A+B)*(a+b) := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (by linarith) hp.le
  have cross : 4*(a*b)≤(A+B)*(a+b) := by linarith only [sq_nonneg (a-b),ds]
  have bound := mul_le_mul_of_nonneg_left cross (sub_nonneg.mpr hr)
  have up : A*b-a*B ≤ (r-1)*(a*b) := by
    linarith only [mul_le_mul_of_nonneg_right ua hb,mul_le_mul_of_nonneg_left lb ha]
  have down : a*B-A*b ≤ (r-1)*(a*b) := by
    linarith only [mul_le_mul_of_nonneg_left ub ha,mul_le_mul_of_nonneg_right la hb]
  rw [hfactor,abs_le]
  exact ⟨(le_div_iff dpos).2 (by linarith only [bound,down]),(div_le_iff dpos).2 (by linarith only [bound,up])⟩

theorem read_square (c x e : ℝ) (hc : 0≤c) (he : 0≤e) (bound : |c^2-x|≤e) :
    |c-Real.sqrt (max 0 x)| ≤ Real.sqrt e := by
  have h := abs_le.mp bound
  have a := Real.sq_sqrt he
  have b := Real.sq_sqrt (le_max_left 0 x)
  have t := Real.sqrt_nonneg (max 0 x)
  have p := Real.sqrt_nonneg e
  have lim : c^2-e ≤ max 0 x ∧ max 0 x ≤ c^2+e :=
    ⟨le_trans (by linarith) (le_max_right _ _),max_le (by nlinarith [sq_nonneg c]) (by linarith)⟩
  rw [abs_le]
  constructor
  · by_contra! hx
    nlinarith [mul_pos (by linarith : 0 < Real.sqrt (max 0 x)-c-Real.sqrt e)
      (by linarith : 0 < Real.sqrt (max 0 x)+c+Real.sqrt e),mul_nonneg hc p]
  · by_contra! hx
    nlinarith [mul_pos (by linarith : 0<c-Real.sqrt (max 0 x)-Real.sqrt e)
      (by linarith : 0<c+Real.sqrt (max 0 x)+Real.sqrt e),mul_nonneg t p]

end MomentBound129


