import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Loop marks from the one-edge deletion recursion. The combinatorial
decoding of marked walks is described separately in Marks190.md. -/
namespace Marks190
open Finset
open scoped BigOperators
noncomputable section

theorem remove (t a b c p : ℝ) (h : 1+t*c ≠ 0)
    (law : p=(a+t*b)/(1+t*c)) :
    p=a+t*b-t*c*p := by
  have e := (eq_div_iff h).mp law
  nlinarith only [e]

theorem reconstruction (t a b c : ℝ) (m : ℕ) :
    (1+t*c)*((∑ i ∈ range m, (-t*c)^i)*(a+t*b)) =
    (1-(-t*c)^m)*(a+t*b) := by
  have v : (1+t*c)*(∑ i ∈ range m, (-t*c)^i)=1-(-t*c)^m := by
    induction m with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ,mul_add,ih,pow_succ]
      ring
  rw [←mul_assoc,v]

theorem repeated {l v r h : ℕ} (len : l=2*r+1+2*h) (support : 2*r+2≤v) :
    l+1-v≤2*h := by omega

theorem marks {X : Type*} (A B : Finset X) (h : ℕ)
    (a : A.card ≤ 2*h) (b : B.card ≤ 2*h) :
    (A.powerset ×ˢ B.powerset).card ≤ 16^h := by
  rw [card_product,card_powerset,card_powerset,←pow_add]
  have y : 16^h=(2:ℕ)^(4*h) := by rw [pow_mul]; norm_num
  rw [y]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem orientation {u v r h na nb : ℕ}
    (len : u+v=2*r+1+2*h)
    (dist : (u=r+2*na ∧ v=r+1+2*nb) ∨ (v=r+2*nb ∧ u=r+1+2*na)) :
    na+nb=h ∧ na≤h := by omega

theorem interpolation {a b w : ℝ} (p : 0≤a) (q : 0≤b) (s : w^3=a^2*b) :
    w≤a+b := by
  by_contra h
  have r : a+b<w := lt_of_not_ge h
  have f : 0≤a+b := by positivity
  have u : a^2*b≤(a+b)^3 := by nlinarith [show 0≤a^3+2*a^2*b+3*a*b^2+b^3 by positivity]
  exact (not_lt_of_ge (s.trans_le u)) (pow_lt_pow_left r f (by decide))

theorem weights (R T x z c : ℝ) (pos : 0≤c) (hr : 0≤R) (ht : 0≤T)
    (hz : 0≤z) (eq : x^3=R^2*T) (l h : ℕ) :
    c*x^l*z^h ≤ c*R^l+c*T^l*(z^3)^h := by
  apply interpolation (by positivity) (by positivity)
  rw [mul_pow,mul_pow,←pow_mul z h 3,mul_comm h 3,pow_mul z 3 h,
      ←pow_mul x l 3,mul_comm l 3,pow_mul x 3 l,eq,mul_pow (R^2) T]
  ring

theorem sample :
    (109/500:ℝ)^3=(594/3125)^2*(6475145/22581504) ∧
    3*(6475145/22581504:ℝ)*(1+16*(43/200)^3)<1 ∧
    3*(109/500:ℝ)*(1+16*(1/32))<1 := by norm_num

#print axioms remove
#print axioms reconstruction
#print axioms repeated
#print axioms marks
#print axioms orientation
#print axioms interpolation
#print axioms weights
#print axioms sample
end
end Marks190
