import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-! Uniform factorial bounds for products with no large index. -/
namespace Factorial194
open Finset
open scoped BigOperators
variable {I : Type*}

theorem asc {a b : ℕ} (h : a≤b) (k : ℕ) : a.ascFactorial k ≤ b.ascFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.ascFactorial_succ,Nat.ascFactorial_succ]
    exact Nat.mul_le_mul (Nat.add_le_add_right h _) ih

theorem shift {b x : ℕ} (h : b≤x) (k : ℕ) :
    (b+k).factorial * x.factorial ≤ b.factorial * (x+k).factorial := by
  rw [←Nat.factorial_mul_ascFactorial,←Nat.factorial_mul_ascFactorial x]
  rw [mul_assoc,mul_comm ((b+1).ascFactorial k)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (asc (Nat.add_le_add_right h _) _))

theorem join (x y : ℕ) :
    x.factorial*y.factorial ≤ (x+y).factorial :=
  Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add x y)

theorem single (s : Finset I) (k : I → ℕ) :
    (∏ i ∈ s,(k i).factorial) ≤ (∑ i ∈ s,k i).factorial := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (Nat.mul_le_mul_left _ ih).trans (join _ _)

theorem two (s : Finset I) (k : I → ℕ) (m b : ℕ)
    (bound : ∀ i∈s,k i≤m) (total : ∑ i∈s,k i≤m+b) :
    (∏ i∈s,(k i).factorial) ≤ m.factorial*b.factorial := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty =>
    rw [prod_empty]
    exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  | @insert i s hi ih =>
    rw [sum_insert hi] at total
    rw [prod_insert hi]
    have xi := bound i (mem_insert_self i s)
    by_cases small : k i≤b
    · have H := ih (b-k i) (fun j hj => bound j (mem_insert_of_mem hj)) (by omega)
      apply (Nat.mul_le_mul_left (k i).factorial H).trans
      rw [mul_left_comm]
      apply Nat.mul_le_mul_left
      simpa only [Nat.add_sub_of_le small] using join (k i) (b-k i)
    · have H := (single s k).trans
        (Nat.factorial_le (show ∑ j ∈ s,k j≤b+(m-k i) by omega))
      apply (Nat.mul_le_mul_left (k i).factorial H).trans
      rw [mul_comm,mul_comm m.factorial]
      simpa only [Nat.add_sub_of_le xi] using shift (show b≤k i by omega) (m-k i)

theorem tail (s : Finset I) (k : I → ℕ) (n N : ℕ)
    (bound : ∀ i∈s,k i<n-N) (total : ∑ i∈s,k i≤n) :
    (∏ i∈s,(k i).factorial) ≤ (n-(N+1)).factorial*(N+1).factorial :=
  two s k _ _ (by intro i hi;specialize bound i hi;omega) (by omega)

theorem central (j : ℕ) :
    4^j ≤ (2*j+1)*(2*j).choose j ∧ (2*j).choose j≤4^j := by
  have e : 4^j=∑ i ∈ range (2*j+1), (2*j).choose i := by
    rw [Nat.sum_range_choose,pow_mul];rfl
  rw [e]
  constructor
  · have h := sum_le_sum (s:=range (2*j+1)) (f:=fun i => (2*j).choose i)
       (g:=fun _ => (2*j).choose j)
       (fun i _ => by simpa using Nat.choose_le_middle i (2*j))
    simpa using h
  · exact single_le_sum (f:=fun i => (2*j).choose i) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (by omega))

#print axioms shift
#print axioms two
#print axioms tail
#print axioms central
end Factorial194
