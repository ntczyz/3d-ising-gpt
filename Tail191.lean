import Green191
import Mathlib.Data.Nat.Choose.Sum

/-! Bounds on all subsequent rows of the two tilted walk kernels. -/
namespace Tail191
open Tilt191 Green191 Finset
open scoped BigOperators
noncomputable section

def bin2 (k : ℕ) := Nat.choose (2*k) k

theorem central (k : ℕ) : bin2 (k+1) ≤ 4*bin2 k := by
  have sym := Nat.choose_symm (show k ≤ 2*k+1 by omega)
  rw [show 2*k+1-k=k+1 by omega] at sym
  have h := Nat.choose_le_middle (k+1) (2*k)
  rw [Nat.mul_div_cancel_left _ Nat.zero_lt_two] at h
  rw [bin2, bin2,show 2*(k+1)=2*k+1+1 by omega, Nat.choose_succ_succ,
      ←sym,Nat.choose_succ_succ]
  linarith! only [h]

def W (k j : ℕ) := k.choose j ^ 2 * bin2 j

theorem sq (x y : ℕ) : 2*(x+y)^2 ≤ 3*x^2+6*y^2 := by
  have h : 2*((x:ℤ)+y)^2 ≤ 3*(x:ℤ)^2+6*(y:ℤ)^2 := by
    nlinarith only [sq_nonneg ((x:ℤ)-2*y)]
  exact_mod_cast h

theorem W_step (k j : ℕ) :
    2 * W (k+1) (j+1) ≤ 12 * W k j + 6 * W k (j+1) := by
  unfold W
  rw [Nat.choose_succ_succ,← mul_assoc]
  apply le_trans (Nat.mul_le_mul_right _ (sq _ _))
  rw [add_mul]
  have h := Nat.mul_le_mul_left (3*k.choose j^2) (central j)
  linarith only [h]

theorem row_B (k : ℕ) : B k = ∑ j ∈ range (k+1), W k j := B_ok k

theorem B_step (k : ℕ) : B (k+1) ≤ 9 * B k := by
  have h := sum_le_sum (s:=range (k+1)) (fun j _ => W_step k j)
  rw [←mul_sum,sum_add_distrib,←mul_sum,←mul_sum,←row_B] at h
  have e : (∑ j ∈ range (k+1), W k (j+1)) + W k 0 = B k := by
    rw [←sum_range_succ',sum_range_succ,←row_B]
    simp [W]
  have f : B (k+1) = (∑ j ∈ range (k+1), W (k+1) (j+1))+W (k+1) 0 := by
    rw [row_B, sum_range_succ']
  have z (l : ℕ) : W l 0 = 1 := by simp [W,bin2]
  rw [z] at e f
  linarith! only [e,f,h]

theorem C_bound (k : ℕ) : C k ≤ 7*49^k := by
  have g : 7*49^k=(3+4:ℕ)^(D k) := by
    unfold D
    rw [pow_succ',pow_mul]
    rfl
  rw [C,C_ok k (k+1) le_rfl,g,add_pow]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (range_mono (show k+1 ≤ D k+1 by unfold D; omega)) (fun _ _ _ => Nat.zero_le _))
  apply sum_le_sum
  intro i _
  rw [Nat.cast_id, mul_comm _ ((D k).choose i)]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem N_step (k : ℕ) : rowN (k+1) ≤ 432*rowN k := by
  have h (j : ℕ) : rowN j = bin2 j*B j*12^j := by
    rw [rowN,Return189.ret_ok,B_ok]; rfl
  rw [h,h,pow_succ]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (central k) (B_step k)))
  exact le_of_eq (by ring)

theorem F_bound (k : ℕ) : rowF k ≤ major k := by
  rw [rowF,major]
  apply le_trans (Nat.mul_le_mul_left _ (C_bound k))
  exact le_of_eq (by ring)

theorem F_step (k : ℕ) : major (k+1) ≤ 441*major k := by
  rw [major,major,pow_succ]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 7 (B_step k)))
  exact le_of_eq (by ring)

#print axioms central
#print axioms W_step
#print axioms B_step
#print axioms C_bound
#print axioms N_step
#print axioms F_bound
#print axioms F_step
end
end Tail191
