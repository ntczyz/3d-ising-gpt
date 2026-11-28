import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OctaTilt25

-- In a four-cycle with couplings J, t=tanh J, c is the correlation
-- across one of its edges. A separate pendant bond has correlation t.
theorem shift_identity (t c : ℝ) (hc : (1+t^4)*c=t+t^3) :
    (1+t^4)*((1-(t^3/2)^2)-(1+t*(t^3/2))*(1-c*(t^3/2))) =
    (1-t^2)*t^6/4 := by
  linear_combination (t^3/2 + t^7/4)*hc

theorem saving_pos (t : ℝ) (ht : 0<t) (ht' : t<1) :
    0<(1-t^2)*t^6/((1+t^4)*(4-t^6)) := by
  have h2 : t^2<1 := by nlinarith [mul_pos (sub_pos.mpr ht') (show 0<1+t by positivity)]
  have h6 : t^6<1 := by simpa using (pow_lt_one (le_of_lt ht) ht' (by decide : 6≠0))
  exact div_pos (mul_pos (sub_pos.mpr h2) (pow_pos ht _)) (mul_pos (by positivity) (by linarith))

-- Simultaneously increase a bridge and decrease a more correlated edge.
theorem monotone_bound (t c c0 s : ℝ) (ht : 0≤t) (hs : 0≤s) (hc : c0≤c) :
    (1+t*s)*(1-c*s) ≤ (1+t*s)*(1-c0*s) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) hs]
end OctaTilt25

