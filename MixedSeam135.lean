import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MixedSeam135
open scoped BigOperators

/-- A normalized boundary source loses every marker beyond the first missing
seam. Two disjoint nonempty subsets cannot both be attached to the boundary. -/
theorem flank_allocation (s t : Finset ℕ) (h : Disjoint s t)
    (hs : ∀ i ∈ s, ∀ j ≤ i, j ∈ s) (ht : ∀ i ∈ t, ∀ j ≤ i, j ∈ t) :
    s = ∅ ∨ t = ∅ := by
  by_contra bad
  push_neg at bad
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr bad.1
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr bad.2
  exact Finset.disjoint_left.mp h (hs i hi 0 (Nat.zero_le i)) (ht j hj 0 (Nat.zero_le j))

/-- Four-point min/max estimates cancel every disconnected matching. This
works for any finite family of matchings, with an index attaining max a. -/
theorem crossed_pairings {I : Type*} [Fintype I] [DecidableEq I]
    (a b : I → ℝ) (k : I) (A B : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hmax : ∀ i, a i ≤ a k)
    (hA : a k ≤ A) (hB : b k ≤ B) (huA : A ≤ ∑ i, a i) (huB : B ≤ ∑ i, b i) :
    |A*B - ∑ i, a i*b i| ≤ ∑ i, a i * (∑ j ∈ Finset.univ.erase i, b j) := by
  classical
  have splitSum (i : I) : (∑ j ∈ Finset.univ.erase i, b j) + b i = ∑ j, b j :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have expand : (∑ i, a i * (∑ j ∈ Finset.univ.erase i, b j)) + (∑ i, a i*b i)
      = (∑ i, a i) * ∑ j, b j := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by rw [← mul_add, splitSum])
  have row_nonneg (i : I) : 0 ≤ a i * (∑ j ∈ Finset.univ.erase i, b j) :=
    mul_nonneg (ha i) (Finset.sum_nonneg (fun j _ => hb j))
  have row_le := Finset.single_le_sum (f := fun i => a i * (∑ j ∈ Finset.univ.erase i, b j))
    (fun i _ => row_nonneg i) (Finset.mem_univ k)
  have diag_rest : (∑ i ∈ Finset.univ.erase k, a i*b i) ≤ a k * (∑ i ∈ Finset.univ.erase k, b i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hmax i) (hb i))
  have splitDiag := Finset.sum_erase_add Finset.univ (fun i => a i*b i) (Finset.mem_univ k)
  have hit : a k*b k ≤ A*B := mul_le_mul hA hB (hb k) ((ha k).trans hA)
  have upper := mul_le_mul huA huB ((hb k).trans hB) (Finset.sum_nonneg fun i _ => ha i)
  dsimp only at splitDiag row_le
  exact abs_le.mpr ⟨by linarith only [splitDiag, diag_rest, row_le, hit],
    by linarith only [expand, upper]⟩

/-- A distinct-site alternating cycle is bounded by its length-three path.
The dropped edge is bounded by one. Diagonal entries may be set to zero. -/
theorem cycle_bound {I : Type*} [Fintype I] (L R : I → I → ℝ) (l r : ℝ)
    (hL : ∀ i j, 0 ≤ L i j) (hR : ∀ i j, 0 ≤ R i j) (cap : ∀ i j, R i j ≤ 1)
    (lrow : ∀ i, ∑ j, L i j ≤ l) (rrow : ∀ i, ∑ j, R i j ≤ r) (i : I) :
    (∑ j, L i j * ∑ k, R j k * ∑ m, L k m * R m i) ≤ l * r * l := by
  have hl : 0 ≤ l := (Finset.sum_nonneg (fun j _ => hL i j)).trans (lrow i)
  have hr : 0 ≤ r := (Finset.sum_nonneg (fun j _ => hR i j)).trans (rrow i)
  have inner (k : I) : (∑ m, L k m * R m i) ≤ l :=
    (Finset.sum_le_sum (fun m _ => mul_le_of_le_one_right (hL k m) (cap m i))).trans (lrow k)
  have middle (j : I) : (∑ k, R j k * ∑ m, L k m * R m i) ≤ r*l := by
    apply (Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (inner k) (hR j k))).trans
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (rrow j) hl
  apply (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (middle j) (hL i j))).trans
  rw [← Finset.sum_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (lrow i) (mul_nonneg hr hl)

#print axioms flank_allocation
#print axioms crossed_pairings
#print axioms cycle_bound
end MixedSeam135
