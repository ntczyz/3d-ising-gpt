import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace PartitionDesign9
-- The congruence implies norm at least 10 for every nonzero winding vector.
theorem min_length (x y : ℤ) (h : (x-7*y)%19=0) (hn : x≠0 ∨ y≠0) :
    10 ≤ |x|+|y|+|x+y| := by
  by_contra small
  have hx : -5≤x ∧ x≤5 := by simp only [abs_eq_max_neg] at small; omega
  have hy : -5≤y ∧ y≤5 := by simp only [abs_eq_max_neg] at small; omega
  obtain ⟨hxl,hxr⟩ := hx
  obtain ⟨hyl,hyr⟩ := hy
  interval_cases x <;> interval_cases y <;> norm_num at *
theorem attain : ((-2:ℤ)-7*(-3))%19=0 ∧
    |(-2:ℤ)|+|(-3:ℤ)|+|(-2:ℤ)+(-3)|=10 := by decide
end PartitionDesign9
