import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Ring

namespace Plane212
open Finset

theorem even_block (h : ℕ) :
    (4:ℤ) ∣ (-1:ℤ)^h * (1-2*(h:ℤ))-1 := by
  induction h with
  | zero => simp
  | succ h ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨c + (-1:ℤ)^h * h,?_⟩
    rw [pow_succ,Nat.cast_succ]
    linear_combination hc

theorem odd_pair (m n : ℕ) :
    (4:ℤ) ∣ (1-(2*(m:ℤ)+1))*(1-(2*(n:ℤ)+1)) := by
  exact ⟨m*n,by ring⟩

theorem all_even {I : Type} (s : Finset I) (h : I → ℕ) :
    (4:ℤ) ∣ (-1:ℤ)^(∑ i ∈ s, h i) *
      (∏ i ∈ s, (1-2*(h i:ℤ))) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,pow_add]
    obtain ⟨a,ha⟩ := even_block (h i)
    obtain ⟨b,hb⟩ := ih
    refine ⟨a+(-1:ℤ)^h i * (1-2*(h i:ℤ))*b,?_⟩
    linear_combination ha+((-1:ℤ)^h i * (1-2*(h i:ℤ)))*hb

variable {R : Type} [CommRing R]

theorem double_cycle (h : (4:R)=0) (x y : R) : (2*x)*(2*y)=0 := by
  linear_combination x*y*h

theorem correction (h : (4:R)=0) {D Z p : R}
    (he : D-Z=2*D*p) : Z=D*(1+2*p) := by
  linear_combination -he - D*p*h

theorem odd_root (h : (4:R)=0) (p : R) (m : ℕ) :
    (1+2*p)^(2*m+1) = 1+2*p := by
  have hs : (1+2*p)^2=1 := by linear_combination (p+p^2)*h
  rw [pow_succ,pow_mul,hs,one_pow,one_mul]

theorem common_factor (a b c d e f : R) (ha : a = c*d) (hb : b = c*e)
    (hbe : b*f=1) (g : R) (he : e*g=1) : a*f=d*g := by
  rw [ha]
  rw [hb] at hbe
  linear_combination d*g*hbe - c*d*f*he

#print axioms even_block
#print axioms odd_pair
#print axioms all_even
#print axioms double_cycle
#print axioms correction
#print axioms odd_root
#print axioms common_factor
end Plane212
