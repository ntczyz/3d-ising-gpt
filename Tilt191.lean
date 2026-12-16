import Return189
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination

/-! Integer certificates at t=109/500, s=3/4 for a pair of walks with
a common endpoint. All large finite comparisons use kernel reduction. -/
namespace Tilt191
open Finset
open scoped BigOperators
noncomputable section

def a : ℕ := 11259700000^2
def b : ℕ := 238034253227^2
def c : ℕ := 961965746773
def d : ℕ := 1190171266135
def B (j : ℕ) := Return189.row j (j+1)
def D (j : ℕ) := 2*j+1
def mulC (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => mulC j i + Return189.bin (D j) i *
       (3^i * 4^(D j-i) - 3^(D j-i)*4^i)
def C (j : ℕ) := mulC j (j+1)
def rowF (j : ℕ) := B j * C j
def rowN (j : ℕ) := Return189.ret j * 12^j
def poly (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => poly f i * b + f i * a^i
def gap (m : ℕ) := b-m*a

theorem B_ok (j : ℕ) :
    B j = ∑ i ∈ range (j+1), Nat.choose j i^2*Nat.choose (2*i) i :=
  Return189.row_ok _ _ le_rfl

theorem C_ok (j l : ℕ) (h : l≤j+1) :
    mulC j l = ∑ i ∈ range l, Nat.choose (D j) i *
      (3^i * 4^(D j-i) - 3^(D j-i)*4^i) := by
  induction l with
  | zero => simp [mulC]
  | succ i ih =>
    rw [mulC, ih (by omega), sum_range_succ,
        Nat.choose_eq_factorial_div_factorial (by unfold D; omega : i ≤ D j)]
    rfl

theorem dif (j i : ℕ) (h : i ≤ j) :
    3^(D j-i)*4^i ≤ 3^i*4^(D j-i) := by
  have e : D j-i = i + (D j-2*i) := by unfold D; omega
  rw [e,pow_add,pow_add]
  have g : (3:ℕ)^(D j-2*i) ≤ 4^(D j-2*i) := Nat.pow_le_pow_left (by decide) _
  simpa only [mul_assoc,mul_left_comm,mul_comm] using
    Nat.mul_le_mul_left (3^i*4^i) g

theorem gaps : 432*a<b ∧ 441*a<b := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem n_lower : 111*d*b^95 ≤ 100*c*poly rowN 96 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem n_upper :
    1000*c*(gap 432*poly rowN 96+rowN 96*a^96) ≤
    1117*d*gap 432*b^95 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9000000 in
theorem f_upper :
    100*c^2*(gap 441*poly rowF 96+7*B 96*49^96*a^96) ≤
    436*d^2*gap 441*b^95 := by decide

#print axioms B_ok
#print axioms C_ok
#print axioms dif
#print axioms gaps
#print axioms n_lower
#print axioms n_upper
#print axioms f_upper
end
end Tilt191
