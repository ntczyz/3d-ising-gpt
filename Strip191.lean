import Suffix191
import Mathlib.Tactic.LinearCombination

/-! From the tilted length bound to geometric layer tails and to the
scalar factors in the complex continuation argument. -/
namespace Strip191
open Grow191 Finset
open scoped BigOperators
noncomputable section

def pos : ℝ := 1090*scale
def neg : ℝ := 981*scale
def top : ℝ := 207/1000

theorem values :
    109/500<pos ∧ 9/10*pos=neg ∧ top^2<pos*neg ∧
    3*(pos+neg)≤5/4 ∧ 0<q ∧ q<1 ∧ 2*(5/4)^5≤7*q^5 := by
  norm_num [pos,neg,scale,top,q]

theorem triangle (x y : ℝ) (_a : 0≤x) (b : 0≤y) (p : x≤109/500) (r : y≤9/10) :
    x < pos ∧ x*y<neg := by
  have h := values.1
  have e := mul_le_mul p r b (by norm_num : (0:ℝ)≤109/500)
  norm_num [neg,scale]
  exact ⟨p.trans_lt h,by linarith only [e]⟩

theorem sides (x y : ℝ) (a : 0≤x) (b : 0<y) (p : x≤top) (_r : y≤1)
    (h : 9/10≤y^2) : x/y<pos ∧ (9/10)*(x/y)<neg := by
  have u : top^2 < (pos*y)^2 := by
    rw [mul_pow]
    apply lt_of_lt_of_le values.2.2.1
    have v := mul_le_mul_of_nonneg_left h (sq_nonneg pos)
    rw [←values.2.1]
    linarith only [v]
  have po : 0<pos := by norm_num [pos,scale]
  have g : x/y<pos := (div_lt_iff b).mpr (by
    have z := mul_pos po b
    nlinarith only [p,u,z,a])
  exact ⟨g, by rw [←values.2.1]; linarith only [g]⟩

theorem first_five (k i : ℕ) (u : i<7776) :
    (5/4)^5*((words k i:ℝ)*scale^k) ≤ 7*q^(5+k) := by
  apply le_trans (mul_le_mul_of_nonneg_left (bound k i u) (by norm_num))
  rw [pow_add]
  have e : 2*(5/4)^5 ≤ 7*q^5 := values.2.2.2.2.2.2
  have h := mul_le_mul_of_nonneg_right e (pow_nonneg values.2.2.2.2.1.le k)
  linarith only [h]

theorem tail (r k : ℕ) :
    (∑ j ∈ range k, (8:ℝ)*7*q^(r+j)) +56000*q^(r+k) = 56000*q^r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,←add_assoc r k 1,pow_succ]
    norm_num [q] at *
    linarith

theorem radial (a b t x y d : ℝ) (r : ℕ) (ap : 0<a) (bp : 0≤b)
    (ab : b≤a) (tp : 0≤t) (xp : 0≤x) (yp : 0≤y)
    (xh : x≤56000*(q*b)^r) (yh : y≤56000*(q*b)^r)
    (dh : d≤t*x*y) :
    d/a^(2*r+1) ≤ (t*56000^2/a)*(q^2)^r := by
  have qp : 0<q := values.2.2.2.2.1
  have w : (q*b)^r ≤ (q*a)^r := pow_le_pow_left (by positivity)
    (mul_le_mul_of_nonneg_left ab qp.le) _
  have z := mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ)≤56000)
  have v := mul_le_mul (xh.trans z) (yh.trans z) yp (xp.trans (xh.trans z))
  rw [div_le_iff (by positivity)]
  apply le_trans dh
  rw [mul_assoc t x y]
  apply le_trans (mul_le_mul_of_nonneg_left v tp)
  rw [pow_succ a (2*r),mul_pow q,←pow_mul q, mul_comm 2 r,pow_mul a,pow_mul q]
  exact le_of_eq (by field_simp; ring)

theorem barrier (x y : ℝ) (a : 0≤y) (b : y≤1) :
    0≤x^2-y^2+2*y ∧
    (x^2=1 ∨ y=1 → 1≤x^2-y^2+2*y) := by
  have g := mul_nonneg a (sub_nonneg.mpr b)
  constructor
  · nlinarith
  · rintro (h|h) <;> nlinarith

theorem interior (x y r : ℝ) (a : 0≤y) (b : y≤r) (c : x^2≤r^2) (h : r≤1) :
    x^2-y^2+2*y ≤ 3*r := by
  have g := mul_nonneg (a.trans b) (sub_nonneg.mpr h)
  nlinarith

#print axioms values
#print axioms triangle
#print axioms sides
#print axioms first_five
#print axioms tail
#print axioms radial
#print axioms barrier
#print axioms interior
end
end Strip191
