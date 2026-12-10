import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace BranchTrain144
open scoped BigOperators

/-- Two distinct common neighbours form a square. A transverse tree thus has
at most one common neighbour for each pair of distinct vertices. -/
theorem no_interior_turn {V : Type*} [AddCommGroup V] (edge : V → V → Prop)
    (squareFree : ∀ a b x y, a ≠ b → edge a x → edge b x →
        edge a y → edge b y → x = y)
    (c u v : V) (different : u ≠ v)
    (first : edge (c+u) c) (second : edge (c+v) c)
    (saturatedA : edge (c+u) (c+u+v))
    (saturatedB : edge (c+v) (c+u+v)) : u+v=0 := by
  have h := squareFree (c+u) (c+v) c (c+u+v)
    (fun eq => different (add_left_cancel eq)) first second saturatedA saturatedB
  exact add_left_cancel (a := c) (by simpa only [add_zero, add_assoc] using h.symm)

/-- The two-by-two non-backtracking Green system, after vertical translation
and permutation of the p equivalent leaves. -/
theorem eliminate_leaves {R : Type*} [CommRing R] (p A B t c d k : R)
    (hc : A*c-p*t*d=k) (hd : B*d=t*c) :
    (A*B-p*t^2)*c=B*k := by linear_combination B*hc+p*t*hd

/-- Finite-volume Schur estimate from both row bounds, before passing to ℓ². -/
theorem quadratic_estimate {ι : Type*} (s : Finset ι) (k : ι → ι → ℝ) (x : ι → ℝ)
    (kpos : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ k i j) :
    (∑ i ∈ s, ∑ j ∈ s, k i j*(2*x i*x j)) ≤
      ∑ i ∈ s, ∑ j ∈ s, k i j*(x i^2+x j^2) := by
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x i-x j)]) (kpos i hi j hj)

/-- Coefficientwise action of one moving pole on any input polynomial. -/
theorem dilate {A : Type*} [CommSemiring A] (z b : A) (f : ℕ → A) (N : ℕ) :
    ∑ n ∈ Finset.range N, f n * b^n * z^n =
      ∑ n ∈ Finset.range N, f n * (b*z)^n := by
  apply Finset.sum_congr rfl
  intro n _
  rw [mul_pow,mul_assoc]

/-- Inserting either leaf everywhere and summing its two choices restores the
complete block, including both unrestricted leaf couplings. -/
theorem include_optional {A : Type*} [AddCommGroup A] (g₀ g₁ g₂ : A) :
    g₀ + ((g₁-g₀)+(g₁-g₀)) + (g₂-g₁-g₁+g₀) = g₂ := by abel

def susc (t p : ℚ) : ℚ := (1-t^2)/(1-2*t+(p+1)*t^2-p*t^2/(1-2*t+2*t^2))

theorem norm_and_tail :
    let t : ℚ := 11/50
    let q := t^2*((susc t 0)^2+2*(susc t 1)^2+(susc t 2)^2)
    susc t 0=61/39 ∧ susc t 1=50081/30688 ∧ susc t 2=50081/29357 ∧
    0<q ∧ q<518/1000 ∧
    50*t^2*(14561686601478/10^20)*q^20/(1-q)<137/10^14 := by
  norm_num [susc]

#print axioms no_interior_turn
#print axioms eliminate_leaves
#print axioms quadratic_estimate
#print axioms dilate
#print axioms include_optional
#print axioms norm_and_tail
end BranchTrain144
