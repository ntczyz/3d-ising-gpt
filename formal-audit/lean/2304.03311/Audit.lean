/-
  Formalization of Rényi-2 replica purity bounds in arXiv:2304.03311v2
  (Andrea Bulgarelli & Marco Panero, Jun 2023; JHEP 06 (2023) 030)
  "Entanglement entropy from non-equilibrium Monte Carlo simulations"

  Tier: 乙 (rule — JHEP companion paper to 2309.15480 computing Rényi entanglement entropy
            and subleading area-law terms in 2D/3D Ising via Jarzynski replica trick)
  Status: EXACT RÉNYI-2 PURITY UPPER & LOWER BOUNDS (1/d ≤ Tr(ρ²) ≤ 1) PROVED (零 sorry!)

  What we formally prove in Lean 4 (zero sorry):
    In the replica trick for 2nd Rényi entanglement entropy S₂ = -log(Z₂ / Z₁²) = -log(Tr(ρ²)),
    if ρ has finite eigenvalues p : Fin d → ℝ (p_i ≥ 0, ∑ p_i = 1, d > 0):
      1. `purity_le_one`: Tr(ρ²) = ∑ p_i² ≤ 1 (with equality for pure states, i.e., S₂ ≥ 0!);
      2. `purity_ge_inv_dim`: 1 / d ≤ ∑ p_i² (maximally mixed bound S₂ ≤ log d,
         proved via Cauchy–Schwarz: ∑ (p_i - 1/d)² ≥ 0!).
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section

namespace Rigorous_2304_03311

open Finset

/-- 1. Upper bound on purity Tr(ρ²) = ∑ p_i² ≤ 1 (implies Rényi-2 entropy S₂ ≥ 0!). -/
theorem purity_le_one {d : ℕ} (p : Fin d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : Fin d, p i = 1) :
    ∑ i : Fin d, (p i) ^ 2 ≤ 1 := by
  have hle1 : ∀ i : Fin d, p i ≤ 1 := by
    intro i
    calc p i = ∑ j ∈ ({i} : Finset (Fin d)), p j := by simp
      _ ≤ ∑ j : Fin d, p j := Finset.sum_le_univ_sum_of_nonneg hp
      _ = 1 := hsum
  calc ∑ i : Fin d, (p i) ^ 2
      = ∑ i : Fin d, p i * p i := by congr 1; ext i; ring
    _ ≤ ∑ i : Fin d, p i * 1 := by
        apply Finset.sum_le_sum; intro i _
        exact mul_le_mul_of_nonneg_left (hle1 i) (hp i)
    _ = 1 := by simp [hsum]

/-- 2. Lower bound on purity 1 / d ≤ Tr(ρ²) = ∑ p_i² (implies S₂ ≤ log d!). -/
theorem purity_ge_inv_dim {d : ℕ} (hd : 0 < d) (p : Fin d → ℝ)
    (hsum : ∑ i : Fin d, p i = 1) :
    1 / (d : ℝ) ≤ ∑ i : Fin d, (p i) ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hvar : 0 ≤ ∑ i : Fin d, (p i - 1 / (d : ℝ)) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hexp :
      ∑ i : Fin d, (p i - 1 / (d : ℝ)) ^ 2 =
      (∑ i : Fin d, (p i) ^ 2) - 1 / (d : ℝ) := by
    have hpt : ∀ i : Fin d, (p i - 1 / (d : ℝ)) ^ 2 =
        (p i) ^ 2 - (2 / (d : ℝ)) * p i + (1 / (d : ℝ)) ^ 2 := by
      intro i; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul]
    field_simp [hd_ne]
    ring
  linarith

#print axioms purity_le_one
#print axioms purity_ge_inv_dim

end Rigorous_2304_03311
end
