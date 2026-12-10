import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace PairPlane136
open Finset BigOperators

def cost (a b : ℕ) := a*(a+1)+b*(b+1)

/-- The two odd-particle sectors have total particle count 2r. -/
theorem threshold (a b : ℕ) : (a+b+1)^2/2 ≤ cost a b := by
  have z : ((a:ℤ)+b+1)^2 ≤ 2*((a:ℤ)*(a+1)+(b:ℤ)*(b+1))+1 := by
    nlinarith [sq_nonneg ((a:ℤ)-b)]
  have h : (a+b+1)^2 ≤ 2*(a*(a+1)+b*(b+1))+1 := by exact_mod_cast z
  unfold cost
  omega

theorem balanced_odd (a : ℕ) : (2*a+1)^2/2=cost a a := by
  rw [show (2*a+1)^2=2*cost a a+1 by unfold cost; ring]
  omega

theorem balanced_even (a : ℕ) : (2*a+2)^2/2=cost a (a+1) := by
  rw [show (2*a+2)^2=2*cost a (a+1) by unfold cost; ring]
  omega

/-- Moving one pair toward the smaller sector strictly lowers the entry cost. -/
theorem smooth (a b : ℕ) (sep : a+1 ≤ b) :
    cost (a+1) b < cost a (b+1) := by
  unfold cost
  nlinarith

/-- Leading pole of a geometric denominator after clearing one factor per derivative.
At d=0 only the first Taylor coefficient of the dispersion survives. -/
theorem leading_geometric {R S : Type*} [CommRing R] [CommRing S]
    (atRoot : R →+* S) (d : R) (hd : atRoot d = 0) (a f g : ℕ → R)
    (base : g 0=a 0)
    (step : ∀ n, g (n+1)=d^(n+1)*a (n+1)+
      ∑ i ∈ range (n+1), d^i*f (i+1)*g (n-i)) (n : ℕ) :
    atRoot (g n)=atRoot (a 0)*atRoot (f 1)^n := by
  induction n with
  | zero => simp [base]
  | succ n ih =>
    rw [step,Finset.sum_range_succ']
    simp only [map_add,map_mul,map_pow,map_sum,hd,zero_pow (Nat.succ_ne_zero _),
      zero_mul,Finset.sum_const_zero,zero_add,pow_zero,one_mul,Nat.zero_add,Nat.sub_zero]
    rw [ih,pow_succ]
    ring

/-- Evaluate A(q)=q/(1-q)^2 without choosing a square root of −1. -/
theorem fourth_amplitude {F : Type*} [Field F] [CharZero F] (q : F) (hq : q^2 = -1) :
    q/(1-q)^2 = -(1/2) := by
  have h1 : q≠1 := by
    intro he
    rw [he] at hq
    norm_num at hq
  have h2 : 1-q ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  apply (div_eq_iff (pow_ne_zero _ h2)).2
  calc
    _ = (-(1/2):F)*(1-2*q+q^2) := by rw [hq]; ring
    _ = _ := by ring

theorem fourth_first_three : 2*(4:ℚ)^3*(-(1/2))^8=1/2 ∧
    2*(4:ℚ)^3*(-(1/2))^8*4=2 ∧ 2*(4:ℚ)^3*(-(1/2))^8*48=24 := by norm_num

#print axioms threshold
#print axioms balanced_odd
#print axioms balanced_even
#print axioms smooth
#print axioms leading_geometric
#print axioms fourth_amplitude
#print axioms fourth_first_three
end PairPlane136
