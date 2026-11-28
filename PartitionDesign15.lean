import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

namespace PartitionDesign15
open scoped BigOperators
theorem single_tilt (e E s : ℝ) (he : e≤E) (hs : 1≤s) :
    (1+s*e)*(1+E) ≤ (1+s*E)*(1+e) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hs)]

-- Conditional on an underlying port configuration. A list entry is zero
-- at an unavailable defect and at most E at an available defect.
theorem product_tilt (es : List ℝ) (E s : ℝ) (hE : 0≤E) (hs : 1≤s)
    (h : ∀ e∈es, 0≤e ∧ e≤E) :
    ((es.map (fun e => 1+s*e)).prod)*(1+E)^es.length ≤
    ((es.map (fun e => 1+e)).prod)*(1+s*E)^es.length := by
  induction es with
  | nil => simp
  | cons a es ih =>
    have ha := h a (by simp)
    have ht : ∀ e∈es, 0≤e ∧ e≤E := fun e he => h e (by simp [he])
    have hp : 0≤(es.map (fun e => 1+s*e)).prod := by
      have gen (l : List ℝ) (hl : ∀ e∈l, 0≤e) : 0≤(l.map (fun e => 1+s*e)).prod := by
        induction l with
        | nil => simp
        | cons e l ihl =>
          simp only [List.map_cons,List.prod_cons]
          exact mul_nonneg (add_nonneg zero_le_one (mul_nonneg (by linarith) (hl e (by simp))))
            (ihl (fun x hx => hl x (by simp [hx])))
      exact gen es (fun e he => (ht e he).1)
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ]
    have := mul_le_mul (single_tilt a E s ha.2 hs) (ih ht)
      (mul_nonneg hp (pow_nonneg (by linarith) _))
      (mul_nonneg (add_nonneg zero_le_one (mul_nonneg (by linarith) hE))
        (add_nonneg zero_le_one ha.1))
    nlinarith only [this]

theorem warm_threshold : (325/324 : ℝ)^64 < 5/4 := by norm_num
theorem near_threshold : (4221/4220 : ℝ)^200 < 21/20 := by norm_num
end PartitionDesign15
