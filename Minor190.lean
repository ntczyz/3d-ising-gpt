import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Unnormalised comparison of neighbouring radii. The common part
propagates through second minors. A shortcut chord produces a negative term. -/
namespace Minor190
open Finset
open scoped BigOperators
noncomputable section
variable {I J : Type*}
def det (a b : I → ℝ) (x y : I) := a x*b y-b x*a y

theorem collision (a b : I → ℝ) (x : I) : det a b x x=0 := by
  unfold det
  ring

theorem ratio (a b : I → ℝ) (x y : I) (ha : a y≠0) (hb : b y≠0) :
    a x/a y-b x/b y=det a b x y/(a y*b y) := by
  rw [det,div_sub_div _ _ ha hb,mul_comm (a y) (b x)]

variable [Fintype J]
def act (M : I → J → ℝ) (a : J → ℝ) (i : I) := ∑ j, M i j*a j

theorem split (M : I → J → ℝ) (a b : J → ℝ) (x y : I) :
    det (act M a) (act M b) x y =
    ∑ i, ∑ j, M x i*M y j*det a b i j := by
  unfold det act
  simp only [sum_mul_sum,←sum_sub_distrib]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  ring

theorem exterior (M : I → J → ℝ) (a b : J → ℝ) (x y : I) :
    2*det (act M a) (act M b) x y =
    ∑ i, ∑ j, det (M x) (M y) i j*det a b i j := by
  have e := split M a b x y
  have h := e
  rw [sum_comm] at h
  rw [two_mul]
  conv_lhs => lhs; rw [e]
  conv_lhs => rhs; rw [h]
  simp only [←sum_add_distrib]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  unfold det
  ring

theorem budget (r h : ℕ) (k : ℕ → ℕ)
    (total : (∑ i ∈ range r, (2+2*k i))+1≤2*r+1+2*h) :
    (∑ i ∈ range r, k i) ≤ h := by
  simp only [sum_add_distrib,sum_const,card_range,smul_eq_mul,←mul_sum] at total
  omega

theorem next (j a r : ℕ) (cross : j=2*a+1) (len : j+2*r=2*r+3 ∨ j+(2*r+2)=2*r+3) :
    (j=3 ∧ a=1) ∨ (j=1 ∧ a=0) := by omega

theorem chord (z u v : ℝ) (h : 1+v*u≠0) :
    z*(u+v)/(1+v*u)=
    z*(u+v-v*u^2-v^2*u)+z*(v*u)^2*(u+v)/(1+v*u) := by
  field_simp
  ring

theorem fee (u v : ℝ) :
    (u+v)-(v*u)*(u+v)=(u+v)-v*u^2-v^2*u := by ring

#print axioms collision
#print axioms ratio
#print axioms split
#print axioms exterior
#print axioms budget
#print axioms next
#print axioms chord
#print axioms fee
end
end Minor190
