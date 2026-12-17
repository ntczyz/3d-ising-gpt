import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
set_option autoImplicit false
namespace Interval221

theorem centre (u a b H : ℝ) :
    (1+H)*(1+u*a)*(1+u*b)+(1-H)*(1-u*a)*(1-u*b)=
    2*(1+u^2*a*b+H*u*(a+b)) := by ring

theorem pair (u x y H : ℝ) (p : x*x=1) (q : y*y=1) :
    (1+u^2*x*y+H*u*(x+y))*(1+u^2*x*y-H*u*(x+y))=
    1+u^4-2*H^2*u^2+2*u^2*(1-H^2)*(x*y) := by
  linear_combination (u^4*y^2-H^2*u^2)*p+(u^4-H^2*u^2)*q

noncomputable def divisor (q h : ℝ) := 1+q^2-2*h*q
noncomputable def exchange (q h : ℝ) := 2*q*(1-h)/divisor q h

theorem denomPos (q h : ℝ) (a : 0<q) (b : q<1) (d : h<1) : 0<divisor q h := by
  rw [show divisor q h=(1-q)^2+2*q*(1-h) by unfold divisor;ring]
  have u := sub_pos.mpr d
  have v := sub_pos.mpr b
  positivity

theorem positive (q h : ℝ) (a : 0<q) (b : q<1) (c : 0<h) (d : h<1) :
    0 < exchange q h ∧ exchange q h < exchange q 0 ∧ exchange q 0 < 1 := by
  have u := denomPos q h a b d
  have v := denomPos q 0 a b zero_lt_one
  have w := sub_pos.mpr b
  unfold exchange
  refine ⟨div_pos (mul_pos (by positivity) (sub_pos.mpr d)) u,?_,?_⟩
  · rw [div_lt_div_iff u v]
    have k : 0 < 2*q*h*(1-q)^2 := by positivity
    unfold divisor
    linarith only [k]
  · rw [div_lt_one v]
    unfold divisor
    linarith only [sq_pos_of_pos w]

theorem effective (u x y H : ℝ) (p : x*x=1) (q : y*y=1)
    (v : 0<u^2) (w : u^2<1) (j : H^2<1) :
    (1+u^2*x*y+H*u*(x+y))*(1+u^2*x*y-H*u*(x+y))=
      divisor (u^2) (H^2)*(1+exchange (u^2) (H^2)*(x*y)) := by
  rw [pair u x y H p q,exchange,mul_add,←mul_assoc (divisor (u^2) (H^2)) _ (x*y),
    mul_div_cancel₀ _ (denomPos _ _ v w j).ne']
  unfold divisor
  ring

#print axioms centre
#print axioms pair
#print axioms denomPos
#print axioms positive
#print axioms effective
end Interval221
