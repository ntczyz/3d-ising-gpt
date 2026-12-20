import PrefixRev229Locate
import PrefixRev229Rates

open Cubic Filter Topology Real Set ColumnAudit
noncomputable section
namespace Rev229

variable {a b : ℝ} {s : ℕ → ℝ}

theorem nextRate (r : RateAt s a) :
    Tendsto (fun n : ℕ => log (s (n+1)) / n) atTop (𝓝 a) := by
  unfold RateAt at r
  have y := (r.comp (tendsto_add_atTop_nat 1)).mul
    ((tendsto_const_div_atTop_nhds_zero_nat 1).const_add 1)
  rw [add_zero,mul_one] at y
  refine y.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp
  rw [Nat.cast_succ]
  have c : 0 < (n:ℝ) := by positivity
  field_simp

theorem insideRate (f : ℝ → ℝ) (m : Monotone f) (p : ∀ x : ℝ, 0 < x → 0 < f x)
    (hs : ∀ n, 0 < s n) (t : Tendsto s atTop (𝓝 0))
    (u : RateAt (fun n => f (s n)) a) :
    Tendsto (fun x => log (f x) / (bracket s x:ℝ)) (𝓝[>] 0) (𝓝 a) := by
  have j := bracketLimit hs t
  have e := bracketEvent hs t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((nextRate u).comp j) ((show Tendsto _ _ _ from u).comp j) ?_ ?_
  · filter_upwards [e] with x hx
    exact div_le_div_of_nonneg_right (log_le_log (p _ (hs _)) (m hx.1)) (Nat.cast_nonneg _)
  · filter_upwards [e,self_mem_nhdsWithin] with x hx h
    exact div_le_div_of_nonneg_right (log_le_log (p _ h) (m hx.2)) (Nat.cast_nonneg _)

theorem liftRates {K : ℝ} (k : 0 ≤ K)
    (hs : ∀ n, 0 < s n) (t : Tendsto s atTop (𝓝 0)) (n : b < 0)
    (v : RateAt s b) (r : RateAt (fun n => rightMag K (s n)) a) :
    HasPower (rightMag K) (a/b) := by
  have y := insideRate _ (increasingMag k) (fun _ => rightMag_pos k) hs t r
  have x := insideRate id monotone_id (fun _ u => u) hs t v
  refine ⟨?_,(y.div x n.ne).congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact rightMag_pos k hx
  · filter_upwards [(bracketLimit hs t).eventually (eventually_gt_atTop 0)] with x hx
    exact div_div_div_cancel_right₀ (show (bracket s x:ℝ) ≠ 0 by positivity) (log (rightMag K x)) (log x)

#print axioms nextRate
#print axioms insideRate
#print axioms liftRates

end Rev229
