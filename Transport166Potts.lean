import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
open Finset
open scoped BigOperators
noncomputable section
namespace Transport166
abbrev Color := Bool × Bool

def face (t : ℝ) (x y : Color) := if x=y then 1+t^4 else 2*t^2

def aligned (t : ℝ) (x y : Color) :=
  (1+t^2)^2*(t+t^3)^2+t^2*∑ z : Color, face t x z * face t y z

def sameColor (t : ℝ) := 2*t^2*(1+2*t^2+10*t^4+2*t^6+t^8)
def different (t : ℝ) := t^2*(1+t^2)^2*(1+6*t^2+t^4)

theorem pair (t : ℝ) (x y : Color) :
    aligned t x y = if x=y then sameColor t else different t := by
  let a := 2*t^2
  let b := (1-t^2)^2
  have eq (p q : Color) : face t p q = a+(if p=q then b else 0) := by
    dsimp [face,a,b]
    split <;> ring
  have s (p : Color) : ∑ z,face t p z = 4*a+b := by
    simp [eq,sum_add_distrib,Color]
  have u : ∑ z,face t x z*face t y z = a*(4*a+b)+b*face t y x := by
    simp only [eq x,add_mul,ite_mul,zero_mul,sum_add_distrib,←mul_sum]
    rw [s,sum_ite_eq,if_pos (mem_univ _)]
  rw [aligned,u,eq]
  by_cases h : x=y <;> simp only [h,eq_comm (a:=y),if_true,if_false,a,b,sameColor,different] <;> ring

theorem gap (t : ℝ) : sameColor t-different t=t^2*(1-t^2)^4 := by
  rw [sameColor,different]
  ring

variable {V E : Type} [Fintype E]
theorem potts (t : ℝ) (p : ℕ) (a b : E → V) (color : V → Color) :
    (∏ e, ∏ _ : Fin p, aligned t (color (a e)) (color (b e))) =
    ∏ e, if color (a e)=color (b e) then sameColor t^p else different t^p := by
  refine prod_congr rfl (fun e _ => ?_)
  rw [prod_const,card_univ,Fintype.card_fin,pair]
  split <;> rfl

def blank (t : ℝ) := 1+6*t^4+16*t^6+9*t^8
def half (t : ℝ) := 2*t^2*(1+t^2)*(1+2*t^2+5*t^4)

theorem field_gap (t : ℝ) : blank t - different t = (1-t^2)^3*(1+t^2)^2 := by
  rw [blank,different]
  ring

theorem determinant (t : ℝ) :
    blank t*different t-half t^2=t^2*(1-t^2)^4*(1+t^2)^2*(1+3*t^2)^2 := by
  rw [blank,different,half]
  ring

#print axioms pair
#print axioms gap
#print axioms potts
#print axioms field_gap
#print axioms determinant
end Transport166
