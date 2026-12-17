import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Sparse213
open Finset Real
variable {V : Type} [DecidableEq V]

theorem packets (S : Finset V) (m : ℕ) (r : ℝ) (hr : 1 ≤ r) :
    ((S.powerset.filter (fun t => t.card ≤ m)).card : ℝ) ≤
      r^m * exp ((S.card:ℝ)*(1/r)) := by
  have key : ∑ t ∈ S.powerset, (1/r)^t.card = (1/r+1)^S.card := by
    simpa using (prod_add (fun _ : V => (1/r)) (fun _ => 1) S).symm
  calc
    _ = ∑ _t ∈ S.powerset.filter (fun t => t.card ≤ m), (1:ℝ) := by simp
    _ ≤ ∑ t ∈ S.powerset.filter (fun t => t.card ≤ m), r^m * (1/r)^t.card := by
      apply sum_le_sum
      intro t ht
      rw [one_div_pow, ← div_eq_mul_one_div, one_le_div (by positivity : 0 < r^t.card)]
      exact pow_le_pow_right hr (mem_filter.mp ht).2
    _ ≤ ∑ t ∈ S.powerset, r^m * (1/r)^t.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ ≤ _ := by
      rw [← mul_sum,key,exp_nat_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left (by positivity) (add_one_le_exp (1/r)) _) (by positivity)

theorem packet_log (S : Finset V) (m : ℕ) (r : ℝ) (hr : 1 ≤ r) :
    log ((S.powerset.filter (fun t => t.card ≤ m)).card : ℝ) ≤
      m * log r + (S.card:ℝ)/r := by
  have h : (S.powerset.filter (fun t => t.card ≤ m)).Nonempty := ⟨∅,by simp⟩
  have u := log_le_log (show (0:ℝ)< _ by exact_mod_cast card_pos.mpr h) (packets S m r hr)
  rwa [log_mul (by positivity) (by positivity),log_pow,log_exp,← div_eq_mul_one_div] at u

theorem scales (m : ℕ) :
    (∑ j ∈ range m, ((j:ℝ)+1)/2^j) = 4-(2*m+4)/2^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,pow_succ,Nat.cast_succ]
    field_simp
    ring

theorem boxSum (m : ℕ) : (∑ j ∈ range m, ((j:ℝ)+1)/2^j) ≤ 4 := by
  rw [scales]
  exact sub_le_self _ (by positivity)

#print axioms packets
#print axioms packet_log
#print axioms scales
#print axioms boxSum
end Sparse213
