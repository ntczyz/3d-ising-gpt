import Shell183Return
import Mathlib.Data.Nat.Choose.Basic
namespace Shell183
open Finset
noncomputable section
def C (n k : ℕ) : ℝ := (n.choose k : ℝ)
def T (n k : ℕ) := C n k ^ 2 * C (2*k) k
def A (n : ℕ) := ∑ k ∈ range (n+1), T n k
def U (n : ℕ) := A n / 9^n

theorem cup (n k : ℕ) :
    ((k:ℝ)+1)*C (n+1) (k+1) = ((n:ℝ)+1)*C n k := by
  unfold C
  rw [mul_comm]
  exact_mod_cast (Nat.succ_mul_choose_eq n k).symm

theorem horizontal (n k : ℕ) :
    ((k:ℝ)+1)*C n (k+1) = ((n:ℝ)-k)*C n k := by
  have h := cup n k
  unfold C at *
  rw [Nat.choose_succ_succ,Nat.cast_add] at h
  linarith only [h]

theorem vertical (n k : ℕ) :
    ((n:ℝ)+1-k)*C (n+1) k = ((n:ℝ)+1)*C n k := by
  cases k with
  | zero => simp [C]
  | succ k =>
    have h := cup n k
    have a := horizontal n k
    have p : C (n+1) (k+1) = C n k + C n (k+1) := by
      simp only [C,Nat.choose_succ_succ,Nat.cast_add]
    rw [p] at h ⊢
    rw [Nat.cast_succ]
    linarith only [h,a]

theorem central (k : ℕ) :
    ((k:ℝ)+1)*C (2*(k+1)) (k+1) = 2*(2*(k:ℝ)+1)*C (2*k) k := by
  have u := cup (2*k+1) k
  have v := vertical (2*k) k
  push_cast at u v
  rw [show 2*(k+1) = 2*k+1+1 by omega]
  linarith only [u,v]

theorem shift (n k : ℕ) :
    ((k:ℝ)+1)^3*T n (k+1) = 2*(2*(k:ℝ)+1)*((n:ℝ)-k)^2*T n k := by
  unfold T
  calc
    _ = (((k:ℝ)+1)*C n (k+1))^2*(((k:ℝ)+1)*C (2*(k+1)) (k+1)) := by ring
    _ = _ := by rw [horizontal,central]; ring

theorem down (n k : ℕ) :
    ((n:ℝ)+1-k)^2*T (n+1) k = ((n:ℝ)+1)^2*T n k := by
  unfold T
  rw [← mul_assoc,← mul_pow,vertical,mul_pow,mul_assoc]

theorem beyond (n k : ℕ) (lt : n < k) : T n k = 0 := by
  simp [T,C,Nat.choose_eq_zero_of_lt lt]

theorem summand (n k : ℕ) :
    let m : ℝ := n+2
    (m^4 - (10*m^2-10*m+3)*(m-k)^2 + 9*(m-k)^2*(m-k-1)^2)*T (n+2) k =
    m^4*T (n+2) k - (10*m^2-10*m+3)*m^2*T (n+1) k +
      9*m^2*(m-1)^2*T n k := by
  dsimp
  have h := down (n+1) k
  rw [Nat.cast_succ] at h
  have a := congrArg (fun z : ℝ =>
    (9*((n:ℝ)+1-k)^2-(10*((n:ℝ)+2)^2-10*((n:ℝ)+2)+3))*z) h
  have b := congrArg (fun z : ℝ => 9*((n:ℝ)+2)^2*z) (down n k)
  dsimp only at a b
  linarith only [a,b]

theorem counts (n : ℕ) :
    let m : ℝ := n+2
    m^2*A (n+2) = (10*m^2-10*m+3)*A (n+1) - 9*(m-1)^2*A n := by
  have h := telescope (n+2) (T (n+2)) (fun k _ => shift (n+2) k)
    (beyond _ _ (by omega))
  rw [Nat.cast_add, Nat.cast_ofNat] at h
  simp_rw [summand n] at h
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at h
  have p : ∑ k ∈ range (n+2+1), T (n+1) k = A (n+1) := by
    rw [sum_range_succ,beyond _ _ (by omega),add_zero]
    rfl
  have q : ∑ k ∈ range (n+2+1), T n k = A n := by
    rw [sum_range_succ,beyond _ _ (by omega),add_zero,
      sum_range_succ,beyond _ _ (by omega),add_zero]
    rfl
  rw [p,q,show (∑ k ∈ range (n+2+1), T (n+2) k) = A (n+2) from rfl] at h
  apply mul_left_cancel₀ (show ((n:ℝ)+2)^2 ≠ 0 by positivity)
  dsimp
  linarith only [h]

theorem normalized (j : ℕ) :
    let n : ℝ := j+3
    9*n^2*U (j+3) = (10*n^2-10*n+3)*U (j+2) - (n-1)^2*U (j+1) := by
  have h := counts (j+1)
  dsimp only at h ⊢
  rw [Nat.cast_succ] at h
  unfold U
  rw [pow_succ (9:ℝ) (j+2),pow_succ (9:ℝ) (j+1)]
  field_simp
  have h' := congrArg (fun z : ℝ => z * (9^(j+1))^2) h
  dsimp only at h'
  linarith only [h']

theorem collision_bound (j : ℕ) :
    1/3 ≤ ((j:ℝ)+1)*U (j+1) ∧ ((j:ℝ)+2)*U (j+1) ≤ 1 := by
  apply probability U _ _ normalized
  · norm_num [U,A,T,C,sum_range_succ,Nat.choose]
  · norm_num [U,A,T,C,sum_range_succ,Nat.choose]

end
#print axioms cup
#print axioms horizontal
#print axioms vertical
#print axioms central
#print axioms shift
#print axioms down
#print axioms beyond
#print axioms summand
#print axioms counts
#print axioms normalized
#print axioms collision_bound
end Shell183
