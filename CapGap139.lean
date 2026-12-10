import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CapGap139
open Complex

theorem unit_pair (z w : ℂ) (hz : normSq z = 1) (hw : normSq w = 1) :
    normSq (z-w) + normSq (z+w) = 4 := by
  rw [normSq_sub, normSq_add, hz, hw]
  ring

theorem pair_deficit (a b : ℂ) :
    2*(normSq a + normSq b)-normSq (a+b) = normSq (a-b) := by
  rw [normSq_add, normSq_sub]
  ring

/-- Each of the six unordered pairs occurs once. -/
theorem six_pairs (a b c d : ℂ) :
    normSq (a+b)+normSq (a+c)+normSq (a+d)+normSq (b+c)+normSq (b+d)+normSq (c+d)
       = 2*(normSq a + normSq b + normSq c + normSq d)+normSq (a+b+c+d) := by
  simp only [normSq_apply, add_re, add_im]
  ring

theorem unit_six_lower (a b c d : ℂ)
    (ha : normSq a=1) (hb : normSq b=1) (hc : normSq c=1) (hd : normSq d=1) :
    8 ≤ normSq (a+b)+normSq (a+c)+normSq (a+d)+normSq (b+c)+normSq (b+d)+normSq (c+d) := by
  rw [six_pairs, ha, hb, hc, hd]
  linarith [normSq_nonneg (a+b+c+d)]

#print axioms unit_pair
#print axioms pair_deficit
#print axioms six_pairs
#print axioms unit_six_lower
end CapGap139
