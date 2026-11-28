import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace PartitionDesign8
theorem axial_hex_norm (x y : ℤ) :
    |x|+|y|+|x+y| = 2*max |x| (max |y| |x+y|) := by
  simp only [abs_eq_max_neg]
  omega

-- Counts of oriented monotone 8-step words, with initial site marked.
theorem same_length_different_multiplicity :
    (6 * Nat.choose 8 4 = 420) ∧
    (4 * (Nat.choose 8 4 * Nat.choose 4 2) + 2 * Nat.choose 8 4 + 2 = 1822) := by
  decide
end PartitionDesign8
