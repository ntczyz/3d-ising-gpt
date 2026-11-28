import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring
open scoped BigOperators

namespace MirrorStep126
noncomputable section
variable {Ω : Type} [Fintype Ω]
def congr (U A : Ω → Ω → ℝ) (i j : Ω) :=
  ∑ a, ∑ b, U i a*A a b*U j b
def twist (z : Ω → ℝ) (U : Ω → Ω → ℝ) (i j : Ω) := z i*U i j
theorem twist_congr (z : Ω → ℝ) (U A : Ω → Ω → ℝ) (i j : Ω) :
    congr (twist z U) A i j = z i*z j*congr U A i j := by
  simp only [congr,twist,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring
-- Expand the actual seam bonds one at a time; each gate acquires a signed copy.
def expand : List (ℝ × (Ω → ℝ)) → (Ω → Ω → ℝ) → (Ω → Ω → ℝ) → Ω → Ω → ℝ
  | [], U, A, i, j => congr U A i j
  | (w,z)::tail, U, A, i, j =>
      expand tail U A i j + w*expand tail (twist z U) A i j

theorem expansion (bonds : List (ℝ × (Ω → ℝ))) (U A : Ω → Ω → ℝ) (i j : Ω) :
    expand bonds U A i j =
      ((bonds.map fun b => 1+b.1*b.2 i*b.2 j).prod)*congr U A i j := by
  induction bonds generalizing U with
  | nil => simp [expand]
  | cons b tail ih =>
    obtain ⟨w,z⟩ := b
    simp only [expand,ih,twist_congr,List.map_cons,List.prod_cons]
    ring
end
end MirrorStep126


