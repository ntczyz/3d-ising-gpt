import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
set_option autoImplicit false
namespace Lattice220
open Finset
variable {V : Type} [Fintype V]

theorem pinBridge (s a b : V→ℝ) (c : ℝ) (h : ∀i,a i=b i+c) :
    (∑i,s i*Real.exp (a i))/(∑i,Real.exp (a i))=
    (∑i,s i*Real.exp (b i))/(∑i,Real.exp (b i)) := by
  simp only [h,Real.exp_add,←mul_assoc,←sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_pos c).ne'

theorem oddCancel (e : V ≃ V) (w f : V→ℝ) (p : ∀i,w (e i)=w i)
    (q : ∀i,f (e i) = -f i) : (∑i,w i*f i)=0 := by
  have z := Equiv.sum_comp e (fun i=>w i*f i)
  simp only [p,q,mul_neg,sum_neg_distrib] at z
  linarith

-- b=true when the measured spin product is odd.
theorem pinRead (w f g : V→ℝ) (p : (∑i,w i*g i)=0) (b : Bool)
    (h : (∑i,w i*f i*(if b then 1 else g i))=0) :
    (∑i,w i*f i*(1+g i))/(∑i,w i*(1+g i))=
    (∑i,w i*f i*(if b then g i else 1))/(∑i,w i) := by
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true,mul_one] at h ⊢ <;>
    simp only [mul_add,mul_one,sum_add_distrib,p,h,zero_add,add_zero]

theorem factorTwo (w f g : V→ℝ) (h : ∀i,g i=1 ∨ g i= -1) :
    (∑i,w i*f i*(1+g i))/(∑i,w i*(1+g i))=
    (∑i,w i*f i*(if g i=1 then 1 else 0))/(∑i,w i*(if g i=1 then 1 else 0)) := by
  have a : ∀i,1+g i=(if g i=1 then 1 else 0)*2 := by
    intro i
    rcases h i with p|p <;> rw [p] <;> norm_num
  simp only [a,←mul_assoc,←sum_mul]
  exact mul_div_mul_right _ _ (by norm_num)

#print axioms pinBridge
#print axioms oddCancel
#print axioms pinRead
#print axioms factorTwo
end Lattice220
