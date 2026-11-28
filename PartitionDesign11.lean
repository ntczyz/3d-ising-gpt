import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

namespace PartitionDesign11
-- The first step x has color weight 1. The second step y has weight 2,
-- or z has weight 0. The normal intermediate site has color 0, and
-- the exchanged corner therefore has color 1 or 2 respectively.
def second (b : Bool) : ℤ := if b then 2 else 0
def privateColour (b : Bool) : ℤ := (second b-1)%3
theorem private_distinguishes (a b : Bool) :
    privateColour a=privateColour b ↔ a=b := by cases a <;> cases b <;> decide
theorem read_word (w : ℤ → Bool) (k : ℤ)
    (matchFaces : ∀ j, privateColour (w (j+k))=privateColour (w j)) :
    ∀ j, w (j+k)=w j := fun j => (private_distinguishes ..).mp (matchFaces j)

-- If the integer prefix counts of a mechanical word with irrational slope
-- were periodic, their values at multiples of its period would be n*C.
-- Floor error < 1 then supplies the hypothesis below.
theorem bounded_drift (s : ℝ) (hn : ∀ n : ℕ, |(n:ℝ)*s| ≤ 1) : s=0 := by
  by_contra h
  have hp := abs_pos.mpr h
  obtain ⟨n,hn'⟩ := exists_nat_gt (1/|s|)
  have hbig := (div_lt_iff hp).mp hn'
  have hsmall := hn n
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)] at hsmall
  linarith
end PartitionDesign11
