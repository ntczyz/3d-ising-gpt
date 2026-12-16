import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The sphere construction for extracting a common label from
three pairwise labels. The progression-free test is integral. -/
namespace Triangle193
open Finset
open scoped BigOperators

theorem sphere {I : Type*} (S : Finset I) (x y z : I → ℤ)
    (hm : ∀ i∈S,x i+y i=2*z i)
    (hx : (∑ i∈S,(x i)^2) = ∑ i∈S,(z i)^2)
    (hy : (∑ i∈S,(y i)^2) = ∑ i∈S,(z i)^2) :
    ∀ i∈S,x i=y i ∧ y i=z i := by
  have h : (∑ i∈S,(x i-y i)^2)=0 := by
    calc
      _ = ∑ i∈S, (2*(x i)^2+2*(y i)^2-4*(z i)^2) := by
        apply sum_congr rfl
        intro i hi
        have e : (x i+y i)^2=(2*z i)^2 := congrArg (fun a:ℤ => a^2) (hm i hi)
        linarith only [e]
      _ = _ := by
        rw [sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,hx,hy]
        ring
  intro i hi
  have h' : (x i-y i)^2 ≤ (0:ℤ) := by
    rw [←h]
    exact single_le_sum (f:=fun j => (x j-y j)^2) (fun j _ => sq_nonneg _) hi
  have xy := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h' (sq_nonneg _)))
  exact ⟨xy,by linarith only [xy,hm i hi]⟩

def free (A : Set ℤ) := ∀ x∈A, ∀ y∈A, ∀ z∈A, x+y=2*z → x=y ∧ y=z

theorem compatible (A : Set ℤ) (h : free A) (i j k z : ℤ)
    (a : j-i ∈ A) (b : k-j ∈ A) (c : z∈A) (d : k-i=2*z) :
    j=i+z ∧ k=i+2*z := by
  have e := h _ a _ b _ c (by linarith)
  constructor <;> linarith only [d,e.1,e.2]

theorem readable (i d j e : ℤ) :
    ((i,i+d)=(j,j+e) ∨ (i+d,i+2*d)=(j+e,j+2*e) ∨
      (i+2*d,i)=(j+2*e,j)) → i=j ∧ d=e := by
  simp only [Prod.mk.injEq]
  rintro (⟨a,b⟩|⟨a,b⟩|⟨a,b⟩) <;> constructor <;> linarith only [a,b]

#print axioms sphere
#print axioms compatible
#print axioms readable
end Triangle193
