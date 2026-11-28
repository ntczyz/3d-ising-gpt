import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CausalPerron
open scoped BigOperators

-- The total mass s is split according to agreement on the edge to be added.
-- cosh K is removed, so the two local multipliers are 1+t and 1-t.
theorem insertBond (u v t : ℝ) (hp : 0 < u+v) :
    (1+t)*u+(1-t)*v = (u+v)*(1+t*((u-v)/(u+v))) := by
  field_simp [ne_of_gt hp]
  ring

-- Monotonicity permits different finite pasts for different orientations.
-- The hypothesis c ≤ r is provided by the ferromagnetic correlation inequality.
theorem localLower (u v t c : ℝ) (hp : 0 < u+v) (ht : 0 ≤ t)
    (hc : c ≤ (u-v)/(u+v)) :
    (u+v)*(1+t*c) ≤ (1+t)*u+(1-t)*v := by
  rw [insertBond u v t hp]
  exact mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left hc ht) 1) hp.le

-- The multiplicative lower bounds persist through any sequence of insertions.
theorem prefixLower {n : ℕ} (s b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i)
    (step : ∀ i < n, s i*b i ≤ s (i+1)) :
    s 0 * ∏ i ∈ Finset.range n, b i ≤ s n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right
      (ih (fun i hi => step i (Nat.lt_trans hi (Nat.lt_succ_self n)))) (hb n))
      (step n (Nat.lt_succ_self n))

-- Interval arithmetic only needs a lower mass of agreement and upper mass
-- of disagreement. Positivity of both denominators is stated explicitly.
theorem ratioLower (a b u v : ℝ) (ha : 0 ≤ a) (hv : 0 ≤ v)
    (hau : a ≤ u) (hvb : v ≤ b) (hab : 0<a+b) (huv : 0<u+v) :
    (a-b)/(a+b) ≤ (u-v)/(u+v) := by
  apply (div_le_div_iff hab huv).2
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hvb),
    mul_nonneg (sub_nonneg.mpr hau) (add_nonneg hv (sub_nonneg.mpr hvb))]
end CausalPerron


namespace CausalPerron
-- A certified additive error in one boundary correlation controls the log
-- growth increment without requiring a bound on the number of frontier states.
theorem logSensitivity (t c d : ℝ) (ht : 0 ≤ t) (hc : 0 ≤ c) (hd : c ≤ d) :
    Real.log (1+t*d) - Real.log (1+t*c) ≤ t*(d-c)/(1+t*c) := by
  have hp : 0 < 1+t*c := by linarith [mul_nonneg ht hc]
  have hq : 0 < 1+t*d := by linarith [mul_nonneg ht (le_trans hc hd)]
  rw [← Real.log_div hq.ne' hp.ne']
  calc
    _ ≤ (1+t*d)/(1+t*c)-1 := Real.log_le_sub_one_of_pos (div_pos hq hp)
    _ = _ := by field_simp [hp.ne']; ring
end CausalPerron
