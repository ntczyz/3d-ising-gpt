import Gauss193
import Mathlib.Data.Fintype.Powerset
/-! Exact finite temperature-offset expansion, with the sign of every
surviving source fixed by a quadratic refinement. -/
namespace Shift193
open Finset Gauss193 Frobenius193
open scoped BigOperators
noncomputable section
variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

def J (Q : Bits V → F) (a : Bits V) := ∑ x, sign (Q x+dot a x)

theorem solve (Q : Bits V → F) (A : Bits V → Bits V)
    (pol : ∀ x y,Q (x+y) = Q x+Q y+dot (A y) x)
    (y : Bits V) : J Q (A y) = sign (Q y)*(∑ x,sign (Q x)) := by
  have d := Equiv.sum_comp (swap y) (fun x => sign (Q x))
  change (∑ x, sign (Q (x+y))) = ∑ x,sign (Q x) at d
  rw [J,←d,mul_sum]
  refine sum_congr rfl ?_
  intro x _
  rw [←sign_add,pol]
  have e := vanish (Q y)
  rw [show Q y + (Q x + Q y + dot (A y) x)=Q x+dot (A y) x+(Q y+Q y) by abel,
    e,add_zero]

theorem radical (Q : Bits V → F) (A : Bits V → Bits V)
    (pol : ∀ x y,Q (x+y) = Q x+Q y+dot (A y) x)
    (hn : (∑ x,sign (Q x)) ≠ 0) (h : Bits V) (ker : A h=0) :
    Q h=0 := by
  by_contra hq
  have e : Q h=1 := (show ∀ z:F,z≠0 → z=1 by decide) _ hq
  apply hn
  apply reject Q h
  intro x
  simp [pol,ker,dot,e]

theorem drop (Q : Bits V → F) (A : Bits V → Bits V)
    (pol : ∀ x y,Q (x+y) = Q x+Q y+dot (A y) x)
    (hn : (∑ x,sign (Q x)) ≠ 0) (a h : Bits V) (ker : A h=0)
    (cross : dot a h=1) : J Q a=0 := by
  have hq := radical Q A pol hn h ker
  apply reject (fun x => Q x + dot a x) h
  intro x
  simp only [pol,ker,hq,dot_add,cross]
  have e : dot 0 x=0 := by simp [dot]
  rw [e]
  abel

def src (p r : E → V) (S : Finset E) (i : V) : F :=
    ∑ e∈S, ((if i=p e then 1 else 0)+(if i=r e then 1 else 0))
def diff (p r : E → V) (x : Bits V) (e : E) : F := x (p e)+x (r e)

theorem pair (p r : E → V) (S : Finset E) (x : Bits V) :
    dot (src p r S) x=∑ e∈S,diff p r x e := by
  simp only [dot,src,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  simp [add_mul,sum_add_distrib,ite_mul,diff]

theorem signed_sum (S : Finset E) (w : E → F) :
    sign (∑ e∈S,w e)=∏ e∈S,sign (w e) := by
  induction S using Finset.induction_on with
  | empty => simp [sign]
  | @insert i S hi ih => rw [sum_insert hi,prod_insert hi,sign_add,ih]

def perturbed (Q : Bits V → F) (p r : E → V) (S : Finset E) (z : E → ℤ) :=
   ∑ x,sign (Q x)* ∏ e∈S,(z e*sign (diff p r x e)+1)
theorem expand (Q : Bits V → F) (p r : E → V) (S : Finset E) (z : E → ℤ) :
    perturbed Q p r S z =
    ∑ B ∈ S.powerset, (∏ e∈B,z e) * J Q (src p r B) := by
  simp only [perturbed,Finset.prod_add,prod_const_one,mul_one,prod_mul_distrib,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro B _
  simp only [J,pair,sign_add,signed_sum,mul_sum]
  refine sum_congr rfl ?_
  intros
  ring

#print axioms solve
#print axioms radical
#print axioms drop
#print axioms pair
#print axioms signed_sum
#print axioms expand
end
end Shift193
