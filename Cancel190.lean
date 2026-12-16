import Shell188
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The strictly positive four-walk subfamily. The application to the
three-axis walk uses a multinomial comparison stated in Transfer190.md. -/
namespace Cancel190
open Finset Shell188
open scoped BigOperators
noncomputable section

theorem binomial (n : ℕ) : (2*n+1:ℚ)*(B n)^2 ≤ 16^n := by
  induction n with
  | zero => norm_num [base]
  | succ n ih =>
    have c := central n
    rw [Nat.cast_succ,pow_succ (16:ℚ) n]
    apply le_of_mul_le_mul_left _ (show 0 < ((n:ℚ)+1)^2 by positivity)
    calc
      _ = (2*((n:ℚ)+1)+1)*(2*(2*n+1)*B n)^2 := by
        rw [← c]
        ring
      _ ≤ ((n:ℚ)+1)^2 * ((2*n+1)*(B n)^2*16) := by
        nlinarith only [show (0:ℚ) ≤ 4*(2*n+1)*(B n)^2 by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_left
           (mul_le_mul_of_nonneg_right ih (by norm_num)) (by positivity)

theorem cube_bound (n p : ℝ) (h : 0<n)
    (e : p^2*(2*n+1)*(2*n+2)*(2*n+3) ≤ 27) :
    p ≤ 2/(n*Real.sqrt n) := by
  rw [le_div_iff (by positivity)]
  have sq : (p*(n*Real.sqrt n))^2=p^2*n^3 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt h.le]; ring
  have d : 0≤p^2*(24*n^2+22*n+6) := by positivity
  nlinarith only [sq,d,e,sq_nonneg (p*(n*Real.sqrt n)-2)]

theorem one_tail (x : ℝ) (h : 0<x) :
    2/((x+1)*Real.sqrt (x+1)) ≤ 4/Real.sqrt x-4/Real.sqrt (x+1) := by
  let a := Real.sqrt x
  let b := Real.sqrt (x+1)
  have _ap : 0<a := Real.sqrt_pos.2 h
  have bp : 0<b := Real.sqrt_pos.2 (by positivity)
  have sa : a^2=x := Real.sq_sqrt h.le
  have sb : b^2=x+1 := Real.sq_sqrt (by positivity)
  have s : a≤b := Real.sqrt_le_sqrt (by linarith)
  change 2/((x+1)*b) ≤ 4/a-4/b
  have step : a*(b+a) ≤ 2*(x+1) := by nlinarith
  have r : 2*a ≤ 4*(x+1)*(b-a) := by
    apply le_of_mul_le_mul_right _ (show 0<b+a by positivity)
    have t : (b-a)*(b+a)=1 := by nlinarith
    rw [mul_assoc (4*(x+1)),t]
    linarith
  field_simp
  rw [div_le_div_iff (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right r bp.le]

theorem finite_tail (p : ℕ → ℝ)
    (bound : ∀ i : ℕ, 0<i → p i ≤ 2/((i:ℝ)*Real.sqrt i)) (m : ℕ) :
    (∑ i ∈ range m, p (625+i+1)) + 4/Real.sqrt (625+(m:ℝ)) ≤ 4/25 := by
  induction m with
  | zero =>
    have e : Real.sqrt 625 = 25 := by
      rw [show (625:ℝ)=25^2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [e]
  | succ m ih =>
    rw [sum_range_succ,Nat.cast_succ,←add_assoc (625:ℝ)]
    have a := bound (625+m+1) (by omega)
    push_cast at a
    have t := one_tail (625+(m:ℝ)) (by positivity)
    linarith

theorem union_bound (Q L : ℝ) (miss : L≤6*Q) (tail : Q≤4/25) :
    1/25 ≤ 1-L := by linarith

def h (t : ℚ) (j : ℕ) := ((1+t)^j-(1-t)^j)/((1+t)^j+(1-t)^j)
def mass (t : ℚ) := 6*(h t 6+4*h t 4+5*h t 2)/32
theorem threshold :
    mass (19459556/10^8)<1 ∧ 1<mass (19459557/10^8) ∧
    1<mass (109/500) ∧ mass (1/6)<1 := by
  norm_num [mass,h]

theorem cancel {F O s E : ℝ} (f : 0<F) (lo : 0<s) (le : s≤F)
    (bound : |O-F|≤E) : |O/F-1| ≤ E/s := by
  rw [div_sub_one f.ne',abs_div,abs_of_pos f]
  exact (div_le_div_of_nonneg_right bound f.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans bound) lo le)

#print axioms binomial
#print axioms cube_bound
#print axioms one_tail
#print axioms finite_tail
#print axioms union_bound
#print axioms threshold
#print axioms cancel
end
end Cancel190
