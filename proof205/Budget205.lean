import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Stack205
open Real Finset Filter
open scoped BigOperators Topology
noncomputable section

variable {k m : ℕ}

/-- There are k+1 plane components, counted with multiplicities.
    Every other component uses at least two units of transverse cost. -/
theorem loss (b : Fin (k+1) → ℕ) (h : ∀ i, 2 ≤ b i) (hm : ∑ i, b i = m) :
    (∑ i, (b i)^2) + 2*m*k ≤ m^2 := by
  have each (i) : b i + 2*k ≤ m := by
    have g := sum_le_sum (s := univ.erase i) (fun j _ => h j)
    rw [sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
      Nat.add_sub_cancel,nsmul_eq_mul,mul_comm] at g
    exact (Nat.add_le_add_left g _).trans_eq ((add_sum_erase _ _ (mem_univ i)).trans hm)
  calc
    _ = ∑ i, ((b i)^2 + b i*(2*k)) := by
      rw [sum_add_distrib,← sum_mul,hm]
      ring
    _ ≤ ∑ i, b i * m := by
      apply sum_le_sum
      intro i _
      rw [sq,←Nat.mul_add]
      exact Nat.mul_le_mul_left _ (each i)
    _ = _ := by rw [←sum_mul,hm,sq]

theorem stacked_weight (b : Fin (k+1) → ℕ) (hm : ∑ i, b i = m)
    (h : ∀ i, 2 ≤ b i) {c : ℝ} (hc : 0 ≤ c) :
    (∏ i, exp (c*(b i:ℝ)^2)) ≤ exp (c*(m:ℝ)^2)*exp (-2*c*m)^k := by
  have le : (∑ i, (b i:ℝ)^2) + 2*m*k ≤ (m:ℝ)^2 := by exact_mod_cast loss b h hm
  rw [←exp_sum,←mul_sum,←exp_nat_mul,←exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left le hc]

/-- k free budgets, component-to-log-factor labels, and k displacement
    vectors inside a cube of radius m^2. No choices inside the shapes. -/
theorem label_bound (hm : 1 ≤ m) (hk : k+1 ≤ m) :
    (m+1)^k * (k+1)^(k+1) * ((2*m^2+1)^3)^k ≤ (54*m^9)^k := by
  by_cases zero : k = 0
  · simp [zero]
  have lin : m+1 ≤ 2*m := by omega
  have edge : 2*m^2+1 ≤ 3*m^2 := by nlinarith
  have labels := (Nat.pow_le_pow_left hk (k+1)).trans
    (Nat.pow_le_pow_right (show 0 < m by omega) (show k+1 ≤ 2*k by omega))
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left lin k) labels)
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left edge 3) k)).trans_eq ?_
  rw [pow_mul m 2 k,←mul_pow,←mul_pow]
  congr 1
  ring

def ratio (c C : ℝ) (m : ℕ) := (54*C*(m:ℝ)^9)*exp (-2*c*m)

theorem ratio_zero {c : ℝ} (hc : 0 < c) (C : ℝ) :
    Tendsto (ratio c C) atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 9
    (exp_pos (-2*c)).le (exp_lt_one_iff.mpr (by linarith))
  have g := h.const_mul (54*C)
  rw [mul_zero] at g
  apply g.congr'
  exact eventually_of_forall fun m => by
    dsimp only
    rw [ratio,←exp_nat_mul,mul_comm (m:ℝ) (-2*c),← mul_assoc]

#print axioms loss
#print axioms stacked_weight
#print axioms label_bound
#print axioms ratio_zero
end
end Stack205
