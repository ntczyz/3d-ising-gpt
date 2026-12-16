import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
/-! Formal transformation L=-log(1-Y), z=L/(32+L). -/
namespace LogKernel197
open PowerSeries
noncomputable section

def wt : ℕ → ℕ → ℝ
  | 0,k => if k=0 then 1 else 0
  | _+1,0 => 0
  | n+1,k+1 =>
      (((k:ℝ)+1)*wt n k+(32*n-2*((k:ℝ)+1))*wt n (k+1)+
       ((k:ℝ)+1)*wt n (k+2))/(32*((n:ℝ)+1))

theorem triangle (n k : ℕ) (h : n<k) : wt n k=0 := by
  induction n generalizing k with
  | zero => simp [wt,Nat.ne_of_gt h]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp [wt,ih k (by omega),ih (k+1) (by omega),ih (k+2) (by omega)]

theorem positive (n k : ℕ) : 0≤wt n k := by
  induction n generalizing k with
  | zero =>
    unfold wt
    split <;> norm_num
  | succ n ih =>
    cases k with
    | zero => simp [wt]
    | succ k =>
      have m : 0≤(32*n-2*((k:ℝ)+1))*wt n (k+1) := by
        by_cases g : k+1≤n
        · have eq : (k:ℝ)+1≤n := by exact_mod_cast g
          apply mul_nonneg _ (ih _)
          linarith [show 0≤(n:ℝ) by positivity]
        · rw [triangle n _ (by omega),mul_zero]
      rw [wt]
      exact div_nonneg (add_nonneg
        (add_nonneg (mul_nonneg (by positivity) (ih _)) m)
        (mul_nonneg (by positivity) (ih _))) (by positivity)

abbrev S := PowerSeries ℝ

theorem flow (z L : S) (h : (L+32)*z=L) (d : (1-X)*derivative ℝ L=1) :
    32*((1-X)*derivative ℝ z)=(1-z)^2 := by
  have a : (L+32)*(1-z)=32 := by rw [mul_sub,h]; ring
  have b := congrArg (derivative ℝ) h
  rw [Derivation.leibniz] at b
  have hz : derivative ℝ (32:S)=0 := by
    rw [←map_ofNat (C ℝ) 32]
    ext n
    rw [coeff_derivative,coeff_C,if_neg (Nat.succ_ne_zero n),zero_mul,map_zero]
  simp only [map_add, hz, add_zero, smul_eq_mul] at b
  have c : (L+32)*((1-X)*derivative ℝ z)=1-z := by
    linear_combination (1-(X:S))*b+(1-z)*d
  calc
    _ = ((L+32)*(1-z))*((1-X)*derivative ℝ z) := by rw [a]
    _ = (1-z)*((L+32)*((1-X)*derivative ℝ z)) := by ring
    _ = _ := by rw [c,sq]

theorem coefficient (f : S) (n : ℕ) :
    coeff ℝ n ((1-X)*derivative ℝ f) =
      ((n:ℝ)+1)*coeff ℝ (n+1) f-(n:ℝ)*coeff ℝ n f := by
  rw [sub_mul,one_mul,map_sub,coeff_derivative]
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul,coeff_derivative,Nat.cast_succ]; ring

#print axioms triangle
#print axioms positive
#print axioms flow
#print axioms coefficient
end
end LogKernel197
