import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Shell of radius r+1, both signs of the transverse ordinate, both
endpoints. Last meeting at i corresponds to a first return in r+1-i steps.
The combinatorial interpretation is given in Shell188.md. -/
namespace Shell188
open Finset
open scoped BigOperators

def B (k : ℕ) : ℚ := (Nat.choose (2*k) k : ℚ)
def F (k : ℕ) := 4*B k-B (k+1)

theorem base : B 0 = 1 := by simp [B]

theorem central (k : ℕ) :
    ((k:ℚ)+1)*B (k+1) = 2*(2*(k:ℚ)+1)*B k := by
  have h : (2*k+1)*Nat.choose (2*k) k = Nat.choose (2*k+1) (k+1)*(k+1) :=
    Nat.succ_mul_choose_eq (2*k) k
  have h' : (k+1)*Nat.choose (2*(k+1)) (k+1) =
      2*(2*k+1)*Nat.choose (2*k) k := by
    rw [show 2*(k+1)=2*k+1+1 by omega,Nat.choose_succ_succ',
      Nat.choose_symm_half k]
    rw [Nat.choose_symm_half] at h
    linarith only [h]
  unfold B
  exact_mod_cast h'

theorem primitive (k : ℕ) : (2*(k:ℚ)+1)*F k = B (k+1) := by
  unfold F
  linarith only [central k]

def conv (n : ℕ) := ∑ i ∈ range (n+1), B i*B (n-i)
def weighted (n : ℕ) := ∑ i ∈ range (n+1), (i:ℚ)*B i*B (n-i)

theorem symmetry (n : ℕ) : n*conv n = 2*weighted n := by
  have t : (∑ i ∈ range (n+1), ((n:ℚ)-i)*B i*B (n-i)) = weighted n := by
    unfold weighted
    rw [← sum_range_reflect (fun i => (i:ℚ)*B i*B (n-i)) (n+1)]
    refine sum_congr rfl ?_
    intro i hi
    have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    simp only [Nat.add_sub_cancel,Nat.sub_sub_self h,Nat.cast_sub h]
    ring
  rw [two_mul]
  conv_rhs => rhs; rw [← t]
  unfold conv weighted
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl ?_
  intros
  ring

theorem shift (n : ℕ) : weighted (n+1) = 4*weighted n + 2*conv n := by
  unfold weighted conv
  rw [sum_range_succ',mul_sum,mul_sum,← sum_add_distrib]
  simp only [Nat.cast_zero,zero_mul,add_zero]
  refine sum_congr rfl ?_
  intro i _
  rw [Nat.cast_succ,central,Nat.add_sub_add_right]
  ring

theorem convolution (n : ℕ) : conv n = 4^n := by
  induction n with
  | zero => simp [conv,base]
  | succ n ih =>
    have h := symmetry (n+1)
    rw [Nat.cast_succ,shift] at h
    apply mul_left_cancel₀ (by positivity : (n:ℚ)+1 ≠ 0)
    rw [pow_succ,← ih]
    linarith only [h,symmetry n]

theorem renew (n : ℕ) :
    (∑ i ∈ range (n+1), B i*F (n-i)) = B (n+1) := by
  have h : (∑ i ∈ range (n+1), B i*B (n-i+1)) + B (n+1) = conv (n+1) := by
    unfold conv
    rw [sum_range_succ (fun i => B i*B (n+1-i)),Nat.sub_self,base,mul_one]
    congr 1
    refine sum_congr rfl ?_
    intro i hi
    rw [show n-i+1=n+1-i by simp only [mem_range] at hi; omega]
  calc
    _ = 4*conv n - ∑ i ∈ range (n+1), B i*B (n-i+1) := by
      unfold conv
      rw [mul_sum,← sum_sub_distrib]
      refine sum_congr rfl ?_
      intros
      unfold F
      ring
    _ = _ := by
      rw [convolution (n+1),pow_succ] at h
      rw [convolution]
      linarith only [h]

def heights (n k : ℕ) : ℚ := Nat.choose (k+n) k

def shell (r n : ℕ) : ℚ :=
  4*(∑ i ∈ range (r+1), B i*F (r-i)*
       (heights n (2*(r+1))-heights n (2*i+1))) -
  2*(heights n (2*(r+1))-heights n (2*r+1))

theorem nzero (r : ℕ) : shell r 0 = 0 := by simp [shell,heights]
theorem height_one (k : ℕ) : heights 1 k = (k:ℚ)+1 := by
  simp [heights,Nat.choose_succ_self_right]

theorem collapse (r i : ℕ) (hi : i≤r) :
    B i*F (r-i)*(heights 1 (2*(r+1))-heights 1 (2*i+1)) =
    B i * B (r+1-i) := by
  have h : heights 1 (2*(r+1))-heights 1 (2*i+1) = 2*((r-i:ℕ):ℚ)+1 := by
    rw [height_one,height_one,Nat.cast_sub hi]
    push_cast
    ring
  rw [h,show r+1-i = r-i+1 by omega,← primitive (r-i)]
  ring

theorem first (r : ℕ) :
    shell r 1 = 4*(4^(r+1)-B (r+1))-2 := by
  have h : (∑ i ∈ range (r+1), B i*B (r+1-i)) + B (r+1) = 4^(r+1) := by
    rw [← convolution,conv,sum_range_succ (fun i => B i*B (r+1-i)) (r+1),
        Nat.sub_self,base,mul_one]
  unfold shell
  rw [sum_congr rfl (fun i hi => collapse r i (Nat.le_of_lt_succ (mem_range.mp hi))),
    height_one,height_one]
  push_cast
  linarith only [h]

#print axioms central
#print axioms primitive
#print axioms convolution
#print axioms renew
#print axioms collapse
#print axioms first
end Shell188
