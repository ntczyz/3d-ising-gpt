import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace Plane212
open Finset Nat

def oddPart (n : ℕ) := ∏ i ∈ range n, (2*i+1)
def highPart (n : ℕ) := ∏ i ∈ range n, (2*i+1+2*n)

theorem odd_den (m : ℕ) : oddPart m % 2 = 1 := by
  unfold oddPart
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ,Nat.mul_mod,ih]
    omega

theorem cb_factor (n : ℕ) :
    centralBinom n * factorial n = 2^n * oddPart n := by
  unfold oddPart
  induction n with
  | zero => simp
  | succ n ih =>
    rw [factorial_succ,mul_comm _ (_*_ : ℕ),mul_comm (n+1),mul_assoc,
      succ_mul_centralBinom_succ,prod_range_succ,pow_succ]
    calc
      _ = 2*(2*n+1)*(centralBinom n * factorial n) := by ring
      _ = _ := by rw [ih]; ring

theorem twice_factor (n : ℕ) :
    factorial (2*n) = factorial n * 2^n * oddPart n := by
  unfold oddPart
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega, factorial_succ,factorial_succ,ih,
      factorial_succ,prod_range_succ,pow_succ]
    ring

theorem central_ratio (m : ℕ) :
    centralBinom (2*m)*oddPart m = centralBinom m * highPart m := by
  have h : oddPart (2*m)=oddPart m*highPart m := by
    unfold oddPart highPart
    rw [two_mul,prod_range_add]
    congr 1
    apply prod_congr rfl
    intro i _
    ring
  have e := cb_factor (2*m)
  rw [twice_factor,h,show (2:ℕ)^(2*m)=2^m * 2^m by rw [two_mul,pow_add]] at e
  apply mul_right_cancel₀ (show factorial m * 2^m ≠ 0 from
    mul_ne_zero (factorial_ne_zero _) (pow_ne_zero _ (by decide)))
  calc
    _ = centralBinom (2*m)*(factorial m * 2^m * oddPart m) := by ring
    _ = (centralBinom m * factorial m)*highPart m*2^m := by rw [e, cb_factor]; ring
    _ = _ := by ring

theorem cb_odd (m : ℕ) (hm : 0<m) : (4:ℤ) ∣ (centralBinom (2*m+1):ℤ) := by
  obtain ⟨x,hx⟩ := two_dvd_centralBinom_succ (2*m)
  obtain ⟨y,hy⟩ := two_dvd_centralBinom_of_one_le (show 0<2*m by omega)
  have eq := congrArg (fun t : ℕ => (t:ℤ)) (succ_mul_centralBinom_succ (2*m))
  rw [hx,hy] at eq
  rw [hx]
  dsimp only at eq
  push_cast at eq ⊢
  refine ⟨(2*(2*(m:ℤ))+1)*y - m*x,?_⟩
  linear_combination eq

#print axioms odd_den
#print axioms cb_factor
#print axioms twice_factor
#print axioms central_ratio
#print axioms cb_odd
end Plane212
