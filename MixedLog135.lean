import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MixedLog135
open PowerSeries
open scoped BigOperators

/-- The quadratic coefficient of the formal logarithm of a normalized
partition function, starting from its logarithmic derivative identity. -/
theorem quadratic (W L : PowerSeries ℝ) (hunit : coeff ℝ 0 W = 1)
    (hlog : W * derivative ℝ L = derivative ℝ W) :
    coeff ℝ 2 L = coeff ℝ 2 W - (coeff ℝ 1 W)^2/2 := by
  have p0 : Finset.antidiagonal (0 : ℕ) = {(0,0)} := by decide
  have p1 : Finset.antidiagonal (1 : ℕ) = {(0,1), (1,0)} := by decide
  have h0 := congrArg (coeff ℝ 0) hlog
  have h1 := congrArg (coeff ℝ 1) hlog
  rw [coeff_mul, p0] at h0
  rw [coeff_mul, p1] at h1
  norm_num [coeff_derivative, hunit] at h0 h1
  rw [h0] at h1
  linarith

#print axioms quadratic
end MixedLog135
