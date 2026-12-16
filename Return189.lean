import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Rational certificate for the rooted nonbacktracking loop estimate.
All finite arithmetic in this file is checked by the kernel, without
native compilation of propositions. -/
namespace Return189
open Finset
open scoped BigOperators

def bin (n k : ℕ) := n.factorial / (k.factorial*(n-k).factorial)
def row (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => row n j + bin n j^2*bin (2*j) j

def ret (n : ℕ) := bin (2*n) n * row n (n+1)

theorem row_ok (n l : ℕ) (h : l≤n+1) :
    row n l=∑ j ∈ range l, Nat.choose n j^2*Nat.choose (2*j) j := by
  induction l with
  | zero => simp [row]
  | succ j ih =>
    rw [row,ih (by omega),sum_range_succ,
      Nat.choose_eq_factorial_div_factorial (by omega : j≤n),
      Nat.choose_eq_factorial_div_factorial (by omega : j≤2*j)]
    rfl

theorem ret_ok (n : ℕ) :
    ret n=Nat.choose (2*n) n * ∑ j ∈ range (n+1), Nat.choose n j^2 * Nat.choose (2*j) j := by
  rw [ret,row_ok n (n+1) le_rfl,Nat.choose_eq_factorial_div_factorial (by omega : n≤2*n)]
  rfl

def a : ℕ := 9900^2
def b : ℕ := 59801^2
def gap : ℕ := b-36*a
def poly : ℕ → ℕ
  | 0 => 0
  | n+1 => poly n*b+ret n*a^n

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem finite_bound :
    100*(gap*poly 96+ret 96*a^96) ≤ 143*gap*b^95 := by decide

theorem gap_pos : 36*a<b := by decide

#print axioms ret_ok
#print axioms finite_bound
#print axioms gap_pos
end Return189
