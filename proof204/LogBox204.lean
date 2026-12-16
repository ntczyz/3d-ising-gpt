import Product204
import Jet204

namespace Rim204
open Finset PowerSeries
open scoped BigOperators
noncomputable section
variable {F : Type*} [Field F] {z : Rows F}

/-- log(1+z) with its linear term separated. For a Good z,
    high_power_off justifies neglecting every power beyond the sum. -/
def logSeries (z : Rows F) : Rows F := PowerSeries.mk fun m =>
  coeff _ m z + ∑ t ∈ range m, Polynomial.C ((-1:F)^(t+1) / ((t+2:ℕ):F)) *
    coeff _ m (z^(t+2))

theorem log_upper (hz : Good z) : quadratic (logSeries z) := by
  intro m
  rw [logSeries,coeff_mk]
  refine le_trans (Nat.mul_le_mul_left _ (Polynomial.natDegree_add_le _ _)) ?_
  rw [Nat.mul_comm,← Nat.le_div_iff_mul_le (by decide : 0<4),max_le_iff]
  constructor
  · rw [Nat.le_div_iff_mul_le (by decide : 0<4),Nat.mul_comm]
    exact hz.degree m
  · rw [Nat.le_div_iff_mul_le (by decide : 0<4),Nat.mul_comm]
    apply degree_sum
    intro t _
    refine le_trans (Nat.mul_le_mul_left _ Polynomial.natDegree_mul_le) ?_
    rw [Polynomial.natDegree_C,zero_add]
    exact (good_pow hz (t+1)).degree m

theorem log_rim (hz : Good z) (r k : ℕ) (hk : k < r) :
    (coeff _ (2*r) (logSeries z)).coeff (r^2-k) =
    (coeff _ (2*r) z).coeff (r^2-k) := by
  rw [logSeries,coeff_mk,Polynomial.coeff_add,Polynomial.finset_sum_coeff]
  suffices h : ∀ t : ℕ, (coeff _ (2*r) (z^(t+2))).coeff (r^2-k) = 0 by
    simp only [Polynomial.coeff_C_mul,h,mul_zero,sum_const_zero,add_zero]
  exact fun t => pow_off_rim hz r k t hk

variable {I : Type*} [Fintype I]

def excitation (F : Type*) [Field F] (u v : I → ℕ) : Rows F :=
  PowerSeries.mk fun m => ∑ s, if v s = m ∧ 0 < m then
    Polynomial.monomial (u s) (1:F) else 0

def pick (F : Type*) [Field F] (u v a m : ℕ) : F :=
  if v = m ∧ 0 < m then (if u = a then 1 else 0) else 0

lemma count_at (F : Type*) [Field F] (u v : I → ℕ) (a m : ℕ) :
    (coeff _ m (excitation F u v)).coeff a = ∑ s, pick F (u s) (v s) a m := by
  rw [excitation,coeff_mk,Polynomial.finset_sum_coeff]
  apply sum_congr rfl
  intro s _
  by_cases h : v s = m ∧ 0 < m
  · simp only [pick,if_pos h,Polynomial.coeff_monomial]
  · simp only [pick,if_neg h,Polynomial.coeff_zero]

lemma good_excitation (F : Type*) [Field F] (u v : I → ℕ)
    (cap : ∀ i, 4*u i ≤ (v i)^2) (low : ∀ i, v i ≠ 1) :
    Good (excitation F u v) where
  degree := by
    intro m
    rw [excitation,coeff_mk]
    apply degree_sum
    intro s _
    split
    · rename_i h
      exact (Nat.mul_le_mul_left 4 (Polynomial.natDegree_monomial_le _)).trans
        (h.1 ▸ cap s)
    · simp
  start := by
    intro m hm
    rw [excitation,coeff_mk]
    apply sum_eq_zero
    intro s _
    rw [if_neg (by have := low s; omega)]

#print axioms log_upper
#print axioms log_rim
#print axioms count_at
#print axioms good_excitation
end
end Rim204
