import Wrap65
import Mathlib.Algebra.Polynomial.Coeff

namespace Seam66
open Polynomial
abbrev P := Polynomial ℤ
noncomputable def signedPaths (m : ℕ) : P := (1-X)^m*(1+X)^m
theorem cancel_pairs (m : ℕ) : signedPaths m = (1-X^2)^m := by
  unfold signedPaths
  rw [←mul_pow]
  congr 1
  ring

theorem even_coeff (m j : ℕ) :
    ((1-X^2 : P)^m).coeff (2*j) = (-1:ℤ)^j * (m.choose j : ℤ) := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j => simp [Nat.choose_zero_succ, Polynomial.coeff_one]
  | succ m ih =>
    rw [pow_succ,mul_sub,mul_one,coeff_sub]
    cases j with
    | zero => simp [Polynomial.coeff_mul_X_pow']
              simpa using ih 0
    | succ j =>
      have hn : 2*(j+1)=2*j+2 := by omega
      rw [hn, coeff_mul_X_pow, ←hn, ih, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

-- Combining the two determinant terms uses adjacent *even* coefficients.
theorem signed_determinant (k : ℕ) :
    (-1:ℤ)^k * ((signedPaths (2*k)).coeff (2*k) +
      (signedPaths (2*k)).coeff (2*(k+1))) =
      ((2*k).choose k : ℤ) - ((2*k).choose (k+1) : ℤ) := by
  rw [cancel_pairs, even_coeff, even_coeff, pow_succ]
  have hs : (-1:ℤ)^k * (-1)^k = 1 := by rw [←mul_pow]; norm_num
  linear_combination (((2*k).choose k : ℤ)-((2*k).choose (k+1) : ℤ))*hs

-- The finite Gram spectral sum left by pairwise subtraction of seam phases.
theorem spectral_positive {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (c : ι → ι → ℝ) (ha : ∀ i, 0 ≤ a i) (k m : ℕ) :
    0 ≤ ∑ i, ∑ j, (c i j)^2 * (a i)^k * (a j)^m := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (ha i) _)) (pow_nonneg (ha j) _)

end Seam66
