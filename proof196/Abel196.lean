import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
/-! A quantitative one-sided truncation estimate with no sign hypothesis. -/
namespace Abel196
open Finset Filter
open scoped BigOperators Topology
noncomputable section

def rad (N : ℕ) : ℝ := 1-1/(N+1:ℝ)
def cut (a : ℕ → ℝ) (N : ℕ) := ∑ k ∈ range (N+1),a k
def cost (a : ℕ → ℝ) (m : ℕ) := ∑ k ∈ range m,(k:ℝ)*|a k|

theorem radius (N : ℕ) : 0≤rad N ∧ rad N<1 := by
  unfold rad
  constructor
  · apply sub_nonneg.mpr
    rw [div_le_iff (by positivity)]
    simp
  · exact sub_lt_self _ (by positivity)

theorem weight (r : ℝ) (p : 0≤r) (h : r≤1) (k : ℕ) :
    |1-r^k|≤ (k:ℝ)*(1-r) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_one k p h)),←geom_sum_mul_neg]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr h)
  calc
    _ ≤ ∑ _i ∈ range k,(1:ℝ) := sum_le_sum fun i _ => pow_le_one i p h
    _ = _ := by simp

theorem head (a : ℕ → ℝ) (N : ℕ) :
    |cut a N-cut (fun k => a k*(rad N)^k) N|≤cost a (N+1)/(N+1:ℝ) := by
  obtain ⟨p,h⟩ := radius N
  rw [cut,cut,←sum_sub_distrib,cost,Finset.sum_div]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro k _
  rw [←mul_one (a k),mul_assoc,one_mul,←mul_sub,abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (weight _ p h.le k) (abs_nonneg _))
  rw [rad,mul_one]
  apply le_of_eq
  ring

theorem early (a : ℕ → ℝ) (N m : ℕ) (hm : m≤N+1)
    (ε : ℝ) (p : 0≤ε) (bound : ∀ k≥m,(k:ℝ)*|a k|≤ε) :
    cost a (N+1)/(N+1:ℝ)≤cost a m/(N+1:ℝ)+ε := by
  have u : cost a (N+1)≤cost a m+(N+1:ℝ)*ε := by
    unfold cost
    rw [←sum_range_add_sum_Ico _ hm]
    apply add_le_add_left
    calc
      _ ≤ ∑ _k ∈ Ico m (N+1), ε := sum_le_sum fun k hk => bound k (mem_Ico.mp hk).1
      _ ≤ ∑ _k ∈ range (N+1), ε := sum_le_sum_of_subset_of_nonneg
        (fun _ h => mem_range.mpr (mem_Ico.mp h).2) (fun _ _ _ => p)
      _ = _ := by simp
  have hr : 0<(N+1:ℝ) := by positivity
  apply le_trans (div_le_div_of_nonneg_right u hr.le)
  rw [add_div,mul_div_cancel_left₀ _ hr.ne']

theorem late (a : ℕ → ℝ) (N : ℕ) (ε : ℝ) (p : 0≤ε)
    (bound : ∀ k≥N+1,(k:ℝ)*|a k|≤ε) (v : ℝ)
    (eq : HasSum (fun k => a k*(rad N)^k) v) :
    |v-cut (fun k => a k*(rad N)^k) N|≤ε := by
  obtain ⟨hp,h1⟩ := radius N
  have b (k : ℕ) (hk : N+1≤k) : |a k|≤ε*(1-rad N) := by
    rw [rad,sub_sub_cancel,←div_eq_mul_one_div,le_div_iff (by positivity),mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (abs_nonneg _)) (bound k hk)
  have L := (eq.tendsto_sum_nat.sub
      (tendsto_const_nhds (x:=cut (fun k => a k*(rad N)^k) N))).abs
  apply le_of_tendsto L
  filter_upwards [eventually_ge_atTop (N+1)] with M hM
  simp only [cut,←sum_range_add_sum_Ico _ hM,add_sub_cancel_left]
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ k ∈ Ico (N+1) M, ε*(1-rad N)*(rad N)^k := by
      apply sum_le_sum
      intro k hk
      rw [abs_mul,abs_of_nonneg (pow_nonneg hp k)]
      exact mul_le_mul_of_nonneg_right (b k (mem_Ico.mp hk).1) (pow_nonneg hp _)
    _ ≤ ∑ k ∈ range M, ε*(1-rad N)*(rad N)^k := by
      exact sum_le_sum_of_subset_of_nonneg (fun _ h => mem_range.mpr (mem_Ico.mp h).2)
        (fun k _ _ => mul_nonneg (mul_nonneg p (sub_nonneg.mpr h1.le)) (pow_nonneg hp _))
    _ ≤ ε := by
      rw [←mul_sum,mul_assoc,mul_neg_geom_sum]
      exact mul_le_of_le_one_right p (sub_le_self _ (pow_nonneg hp _))

#print axioms radius
#print axioms weight
#print axioms head
#print axioms early
#print axioms late
end
end Abel196
