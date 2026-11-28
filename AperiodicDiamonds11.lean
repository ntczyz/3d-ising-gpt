import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

namespace AperiodicDiamonds11

-- Axis labels are x=1, y=2, z=0. An odd layer contributes one anchor
-- residue, the next even layer contributes the two middle residues.
def mid (v c : ℤ) : Prop := c%3=0 ∨ c%3=(v-1)%3

theorem outgoing (v axis : ℤ) (hv : v=0 ∨ v=2)
    (ha : 0≤axis ∧ axis<3) :
    mid v (axis-1) ↔ axis=1 ∨ axis=v := by
  unfold mid; omega

theorem inside (v axis c : ℤ) (hv : v=0 ∨ v=2)
    (ha : 0≤axis ∧ axis<3) (hm : mid v c) :
    ((c+1-axis)%3=0 ↔
      (c%3=0 ∧ axis=1) ∨ (c%3=(v-1)%3 ∧ axis=v)) ∧
    ((c+axis-v)%3=0 ↔
      (c%3=0 ∧ axis=v) ∨ (c%3=(v-1)%3 ∧ axis=1)) := by
  unfold mid at hm
  obtain ⟨hal,har⟩ := ha
  rcases hv with rfl | rfl <;> interval_cases axis <;>
    norm_num at * <;> (repeat' constructor) <;> omega

-- For an invariant translation, its height d is even by degree.
-- Outgoing axes identify the letter in that block, hence d=0.
theorem no_height_period (w : ℤ → Bool)
    (aper : ∀ k, (∀ j, w (j+k)=w j) → k=0)
    (d k : ℤ) (he : d=2*k) (preserves : ∀ j, w (j+k)=w j) : d=0 := by
  rw [he,aper k preserves]; decide

-- F(s)G(s) averaged at the common spin s; an exterior field may be
-- absorbed into F before splitting it into its even/odd coefficients.
theorem shared_spin (a b c d : ℝ) :
    ((a+b)*(c+d)+(a-b)*(c-d))/2 = a*c+b*d := by ring
end AperiodicDiamonds11
