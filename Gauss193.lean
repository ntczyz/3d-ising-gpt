import Frobenius193
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
/-! A finite Walsh evaluation for a bipartite quadratic Ising phase.
No nonsingular-matrix assumption. -/
namespace Gauss193
open Finset
open scoped BigOperators
open Frobenius193 (F vanish)
noncomputable section
def sign (b : F) : ℤ := if b=0 then 1 else -1
theorem sign_add (a b : F) : sign (a+b)=sign a*sign b := by
  revert b a
  decide

variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Bits (U : Type*) := U → F
def dot (x y : Bits V) : F := ∑ i,x i*y i
def swap (x : Bits V) : Bits V ≃ Bits V := Equiv.addRight x

theorem reject (f : Bits V → F) (d : Bits V) (flip : ∀ x,f (x+d)=f x+1) :
    (∑ x,sign (f x))=0 := by
  have h := Equiv.sum_comp (swap d) (fun x => sign (f x))
  change (∑ x,sign (f (x+d)))=∑ x,sign (f x) at h
  simp_rw [flip,sign_add,show sign 1= -1 by decide,mul_neg_one,sum_neg_distrib] at h
  linarith

theorem dot_add (x y z : Bits V) : dot x (y+z)=dot x y+dot x z := by
  simp [dot,mul_add,sum_add_distrib]

theorem character (a : Bits V) :
    (∑ y, sign (dot a y))=if a=0 then (Fintype.card (Bits V) : ℤ) else 0 := by
  by_cases h : a=0
  · simp [h,dot,sign]
  rw [if_neg h]
  obtain ⟨i,hi⟩ : ∃ i,a i≠0 := by
    by_contra! ha
    exact h (funext ha)
  have one : a i=1 := (show ∀ z:F,z≠0 → z=1 by decide) _ hi
  apply reject (dot a) (fun j => if j=i then 1 else 0)
  intro x
  rw [dot_add]
  simp [dot,mul_ite,one]

variable {U : Type*} [Fintype U] [DecidableEq U]
def phase (B : Bits U → Bits V) (a : Bits U) (b : Bits V) (x : Bits U) (y : Bits V) :=
  dot a x + dot (B x+b) y
def G (B : Bits U → Bits V) (a : Bits U) (b : Bits V) : ℤ :=
  ∑ x, ∑ y, sign (phase B a b x y)

theorem test (u v : Bits V) : u+v=0 ↔ u=v := by
  have t : v+v=0 := by funext i; exact vanish (v i)
  exact ⟨fun e => add_right_cancel (e.trans t.symm), by rintro rfl; exact t⟩

theorem sum_white (B : Bits U → Bits V) (a : Bits U) (b : Bits V) :
    G B a b = (Fintype.card (Bits V) : ℤ) *
        ∑ x, if B x=b then sign (dot a x) else 0 := by
  unfold G phase
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro x _
  simp only [sign_add,←mul_sum,character,test]
  split <;> ring

theorem evaluate (B : Bits U → Bits V) (a : Bits U) (b : Bits V)
    (z : Bits V) (dual : ∀ x, dot a x = dot z (B x)) :
    G B a b = (Fintype.card (Bits V) : ℤ) *
       ((univ.filter fun x => B x=b).card:ℤ) * sign (dot z b) := by
  rw [sum_white,←sum_filter]
  have h : (∑ x ∈ univ.filter (fun x => B x=b), sign (dot a x))=
       ∑ _x ∈ univ.filter (fun x => B x=b), sign (dot z b) := by
    refine sum_congr rfl ?_
    intro x hx
    rw [dual,(mem_filter.mp hx).2]
  rw [h,sum_const,nsmul_eq_mul,mul_assoc]

theorem zero (B : Bits U → Bits V) (a : Bits U) (b : Bits V)
    (d : Bits U) (ker : ∀ x,B (x+d)=B x) (odd : dot a d=1) :
    G B a b=0 := by
  unfold G
  rw [sum_comm]
  refine sum_eq_zero ?_
  intro y _
  apply reject (fun x => phase B a b x y) d
  intro x
  simp only [phase,ker,dot_add,odd]
  abel

#print axioms sign_add
#print axioms reject
#print axioms character
#print axioms sum_white
#print axioms evaluate
#print axioms zero
end
end Gauss193
