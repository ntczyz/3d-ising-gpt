import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith

namespace SeamDensity134
open scoped BigOperators

/-- Keep just the diagonal entries indexed by nearest-neighbour pairs. -/
theorem diagonal_bound {I : Type*} [DecidableEq I] (pairs edges : Finset I)
    (sub : edges ⊆ pairs) (w : I → ℝ) (cov : I → I → ℝ)
    (hw : ∀ i ∈ pairs, 0 ≤ w i) (gks : ∀ i ∈ pairs, ∀ j ∈ pairs, 0 ≤ cov i j)
    (diag : ∀ i ∈ edges, cov i i = 1 - (w i)^2) (l u : ℝ) (hl : 0 ≤ l)
    (hu : u ≤ 1) (bounds : ∀ i ∈ edges, l ≤ w i ∧ w i ≤ u) :
    edges.card * (l^2*(1-u^2)) ≤
      ∑ i ∈ pairs, ∑ j ∈ pairs, w i * w j * cov i j := by
  have nn i hi j hj : 0 ≤ w i * w j * cov i j :=
    mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (gks i hi j hj)
  calc
    _ = ∑ _i ∈ edges, l^2*(1-u^2) := by simp
    _ ≤ ∑ i ∈ edges, ∑ j ∈ pairs, w i*w j*cov i j := by
      apply Finset.sum_le_sum
      intro i hi
      have h := bounds i hi
      have lo := hw i (sub hi)
      have a : l^2 ≤ (w i)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h.1) (add_nonneg lo hl)]
      have b : (w i)^2 ≤ u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (add_nonneg (lo.trans h.2) lo)]
      have c : 0 ≤ 1-u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (add_nonneg (zero_le_one : (0:ℝ) ≤ 1) (lo.trans h.2))]
      have d := mul_le_mul a (sub_le_sub_left b 1) c (sq_nonneg (w i))
      apply le_trans _ (Finset.single_le_sum (fun j hj => nn i (sub hi) j hj) (sub hi))
      simpa [diag i hi, ←sq] using d
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => Finset.sum_nonneg (fun j hj => nn i hi j hj))

#print axioms diagonal_bound
end SeamDensity134
