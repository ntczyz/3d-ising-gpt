import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

namespace HopSupport133
open scoped BigOperators
variable {X : Type*}

/-- Each receiver sums nonnegative weights from its finite predecessor set. -/
def iter (pre : X → Finset X) (weight : X → X → ℝ) (v : X → ℝ) : ℕ → X → ℝ
  | 0 => v
  | n+1 => fun x => ∑ y ∈ pre x, weight x y * iter pre weight v n y

theorem nonneg (pre : X → Finset X) (w : X → X → ℝ) (v : X → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (hv : ∀ x, 0 ≤ v x) (n : ℕ) (x : X) :
    0 ≤ iter pre w v n x := by
  induction n generalizing x with
  | zero => exact hv _
  | succ n ih =>
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hw _ _) (ih y)

theorem beyond (pre : X → Finset X) (w : X → X → ℝ) (v : X → ℝ)
    (height : X → ℕ) (edge : ∀ x, ∀ y ∈ pre x, height x ≤ height y + 1)
    (bound : ℕ) (start : ∀ x, bound < height x → v x = 0)
    (n : ℕ) (x : X) (hx : bound + n < height x) : iter pre w v n x = 0 := by
  induction n generalizing x with
  | zero => exact start x hx
  | succ n ih =>
    apply Finset.sum_eq_zero
    intro y hy
    have h := edge x y hy
    rw [ih y (by omega), mul_zero]

theorem along (pre : X → Finset X) (w : X → X → ℝ) (v : X → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (hv : ∀ x, 0 ≤ v x) (ray : ℕ → X)
    (start : 0 < v (ray 0)) (link : ∀ n, ray n ∈ pre (ray (n+1)))
    (pos : ∀ n, 0 < w (ray (n+1)) (ray n)) (n : ℕ) :
    0 < iter pre w v n (ray n) := by
  induction n with
  | zero => exact start
  | succ n ih =>
    exact lt_of_lt_of_le (mul_pos (pos n) ih) (Finset.single_le_sum
      (fun y _ => mul_nonneg (hw (ray (n+1)) y) (nonneg pre w v hw hv n y)) (link n))

#print axioms beyond
#print axioms along
end HopSupport133
