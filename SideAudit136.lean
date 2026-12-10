import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SideAudit136
open scoped BigOperators

/-- This is the anchored row norm, summing over the second output site j.
One needs a column bound as well as a row bound on C. Symmetry provides the
column bound for physical two-point correlations. -/
theorem anchored_sandwich {I : Type*} [Fintype I] (C F : I → I → ℝ) (χ m : ℝ)
    (pC : ∀ i j, 0≤C i j) (pF : ∀ i j, 0≤F i j)
    (crow : ∀ i, ∑ j,C i j ≤ χ) (ccol : ∀ s, ∑ j,C j s ≤ χ)
    (frow : ∀ r, ∑ s,F r s ≤ m) (i : I) :
    (∑ j, ∑ r, ∑ s, C i r*C j s*F r s) ≤ χ^2*m := by
  have hχ := (Finset.sum_nonneg fun j (_ : j∈(Finset.univ : Finset I)) => pC i j).trans (crow i)
  have hm := (Finset.sum_nonneg fun s (_ : s∈(Finset.univ : Finset I)) => pF i s).trans (frow i)
  have reorder : (∑ j, ∑ r, ∑ s, C i r*C j s*F r s) =
      ∑ r, C i r * ∑ s, F r s * ∑ j,C j s := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have inside (r : I) : (∑ s, F r s * ∑ j,C j s) ≤ m*χ := by
    calc
      _ ≤ ∑ s,F r s*χ := Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (ccol s) (pF r s)
      _ ≤ m*χ := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (frow r) hχ
  rw [reorder]
  calc
    _ ≤ ∑ r, C i r * (m*χ) := Finset.sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_left (inside r) (pC i r)
    _ ≤ χ*(m*χ) := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (crow i) (mul_nonneg hm hχ)
    _ = _ := by ring

section Labelled
variable {R : Type*} [CommRing R]

-- The six slots are permanently labelled by the bits 1,2,4,8,16,32.
-- Their physical sites may coincide.
private def pairings4 (U : ℕ → R) (a b c d : ℕ) :=
  U (a+b)*U (c+d) + U (a+c)*U (b+d) + U (a+d)*U (b+c)

private def mom4 (U : ℕ → R) (a b c d : ℕ) := U (a+b+c+d) + pairings4 U a b c d

private def mom6 (U : ℕ → R) :=
  U 63 +
  ([3,5,9,17,33,6,10,18,34,12,20,36,24,40,48] : List ℕ).foldr
    (fun b s => U b * U (63-b) + s) 0
  + U 3  * pairings4 U 4 8 16 32
  + U 5  * pairings4 U 2 8 16 32
  + U 9  * pairings4 U 2 4 16 32
  + U 17 * pairings4 U 2 4 8 32
  + U 33 * pairings4 U 2 4 8 16

private def splitResponse (U : ℕ → R) (a b c d : ℕ) :=
  U (a+b)*(mom4 U c d 16 32 - U (c+d)*U 48) +
  U (c+d)*(mom4 U a b 16 32 - U (a+b)*U 48)

/-- Expand the ordinary moments by partitions into even cumulant blocks.
After subtracting the three differentiated pair products, only one full
six-slot block and the eight bipartitions separating slots 16 and 32 remain. -/
theorem response_eight (U : ℕ → R) :
    mom6 U - mom4 U 1 2 4 8 * U 48
      - splitResponse U 1 2 4 8 - splitResponse U 1 4 2 8 - splitResponse U 1 8 2 4 =
    U 63 + ([1,2,4,8] : List ℕ).foldr
      (fun a s => U (a+16)*U (15-a+32) + U (15-a+16)*U (a+32) + s) 0 := by
  norm_num [mom6,mom4,pairings4,splitResponse,List.foldr]
  ring
end Labelled

#print axioms anchored_sandwich
#print axioms response_eight
end SideAudit136
