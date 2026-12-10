import TraceThree136
import Mathlib.RingTheory.PowerSeries.Derivative

namespace TraceEquation136
open PowerSeries TraceThree136
noncomputable section

def euler (f : PowerSeries ℚ) := X * derivative ℚ f
def shift (a b : ℚ) (f : PowerSeries ℚ) := a • euler f + b • f
def series : PowerSeries ℚ := PowerSeries.mk moment

theorem coeff_euler (f : PowerSeries ℚ) (n : ℕ) :
    coeff ℚ n (euler f) = (n:ℚ)*coeff ℚ n f := by
  cases n with
  | zero => simp [euler]
  | succ n =>
    rw [euler, coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

theorem coeff_shift (a b : ℚ) (f : PowerSeries ℚ) (n : ℕ) :
    coeff ℚ n (shift a b f) = (a*n+b)*coeff ℚ n f := by
  simp only [shift, map_add, map_smul, coeff_euler, smul_eq_mul]
  ring

/-- The inhomogeneous hypergeometric differential equation, as a formal-series
    identity; shift a b denotes the actual differential operator a·s d/ds+b. -/
theorem equation :
    shift 1 1 (shift 1 2 (shift 1 2 series)) -
      (8:ℚ) • (X * shift 2 1 (shift 2 3 (shift 2 3 series))) = C ℚ 4 := by
  ext n
  cases n with
  | zero => norm_num [map_sub,map_smul,coeff_shift,series,coeff_mk,moment_zero]
  | succ j =>
    simp only [map_sub,map_smul,coeff_succ_X_mul,coeff_shift,series,coeff_mk,
      coeff_C, Nat.succ_ne_zero, if_false, Nat.cast_succ,one_mul,smul_eq_mul]
    linear_combination moment_step j

#print axioms equation
end
end TraceEquation136
