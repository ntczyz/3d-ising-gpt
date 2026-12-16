import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Ghost211
open PowerSeries
noncomputable section

def theta (p : PowerSeries ℤ) : PowerSeries ℤ := X * derivative ℤ p

theorem coeff_theta (n : ℕ) (p : PowerSeries ℤ) :
    coeff ℤ n (theta p) = n * coeff ℤ n p := by
  cases n with
  | zero => simp [theta, coeff_zero_X_mul]
  | succ n => rw [theta,coeff_succ_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

theorem theta_add (p q : PowerSeries ℤ) :
    theta (p+q) = theta p + theta q := by
  rw [theta,theta,theta,map_add,mul_add]

theorem theta_mul (p q : PowerSeries ℤ) :
    theta (p*q) = p*theta q + q*theta p := by
  simp only [theta,Derivation.leibniz,smul_eq_mul]
  ring

theorem theta_C (d : ℤ) (p : PowerSeries ℤ) :
    theta (C ℤ d*p) = C ℤ d * theta p := by
  rw [theta_mul,show theta (C ℤ d) = 0 by simp [theta],mul_zero,add_zero]

theorem theta_one : theta 1 = 0 := by simp [theta,Derivation.map_one_eq_zero]

theorem ratio (g f b c t : PowerSeries ℤ) (d : ℤ)
    (h : g=f*(1+C ℤ (2*d)*t)) (h₁ : theta g=b*g) (h₂ : theta f=c*f)
    (hf : f ≠ 0) :
    (b-c)*(1+C ℤ (2*d)*t)=C ℤ (2*d)*theta t := by
  rw [h, theta_mul, theta_add, theta_one, theta_C, zero_add, h₂] at h₁
  apply mul_left_cancel₀ hf
  linear_combination -h₁

theorem lift_step (U B : PowerSeries ℤ) (d c : ℤ)
    (h : B*(1+C ℤ (2*d)*U) = C ℤ c*theta U) :
    B*(1+C ℤ (2*(2*d))*(U+C ℤ d*U^2)) =
      C ℤ c*theta (U+C ℤ d*U^2) := by
  rw [theta_add,theta_C,pow_two,theta_mul]
  simp only [map_mul,map_ofNat] at h ⊢
  linear_combination (1+2*C ℤ d*U)*h

#print axioms coeff_theta
#print axioms theta_mul
#print axioms ratio
#print axioms lift_step
end
end Ghost211
