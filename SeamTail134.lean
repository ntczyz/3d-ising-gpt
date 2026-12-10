import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace SeamTail134
open Matrix
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem power_rows (A : Matrix I I ℝ) (B : ℝ) (hB : 0 ≤ B)
    (positive : ∀ i j, 0 ≤ A i j) (row : ∀ i, ∑ j, A i j ≤ B) (n : ℕ) :
    (∀ i j, 0 ≤ (A^n) i j) ∧ (∀ i, ∑ j, (A^n) i j ≤ B^n) := by
  classical
  induction n with
  | zero =>
    constructor
    · intro i j
      simp only [pow_zero, Matrix.one_apply]; split <;> norm_num
    · intro i
      simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ' A, pow_succ' B]
    constructor
    · intro i j
      exact Finset.sum_nonneg fun k _ => mul_nonneg (positive i k) (ih.1 k j)
    · intro i
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      calc
        _ = ∑ k, A i k * ∑ j, (A^n) k j := by simp [Finset.mul_sum]
        _ ≤ ∑ k, A i k * B^n := Finset.sum_le_sum
          (fun k _ => mul_le_mul_of_nonneg_left (ih.2 k) (positive i k))
        _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (row i) (pow_nonneg hB n)

theorem quadratic_upper (A : Matrix I I ℝ) (b : ℝ) (sym : A.transpose=A)
    (positive : ∀ i j, 0 ≤ A i j) (row : ∀ i, ∑ j, A i j ≤ b) (c : I → ℝ) :
    c ⬝ᵥ (A *ᵥ c) ≤ (∑ i, (c i)^2)*b := by
  have symm (i j : I) : A j i = A i j := congrFun (congrFun sym i) j
  have hfirst : (∑ i, ∑ j, (c i)^2 * A i j) ≤ (∑ i, (c i)^2)*b := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (row i) (sq_nonneg _)
  have hsecond : (∑ i, ∑ j, (c j)^2 * A i j) = ∑ i, ∑ j, (c i)^2 * A i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [symm i j]
  have doubled : 2*(c ⬝ᵥ (A *ᵥ c)) ≤ (∑ i, ∑ j, (c i)^2 * A i j) +
      (∑ i, ∑ j, (c j)^2 * A i j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    nlinarith [mul_nonneg (sq_nonneg (c i-c j)) (positive i j)]
  rw [hsecond] at doubled
  linarith

theorem seam_tail (A : Matrix I I ℝ) (B : ℝ) (hB : 0 ≤ B) (sym : A.transpose=A)
    (positive : ∀ i j, 0 ≤ A i j) (row : ∀ i, ∑ j, A i j ≤ B)
    (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) (n : ℕ) :
    0 ≤ c ⬝ᵥ ((A^n) *ᵥ c) ∧ c ⬝ᵥ ((A^n) *ᵥ c) ≤ (∑ i, (c i)^2)*B^n := by
  obtain ⟨ha, hb⟩ := power_rows A B hB positive row n
  constructor
  · apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (hc i) (Finset.sum_nonneg fun j _ => mul_nonneg (ha i j) (hc j))
  · apply quadratic_upper _ _ _ ha hb
    rw [Matrix.transpose_pow, sym]

#print axioms power_rows
#print axioms seam_tail
end SeamTail134
