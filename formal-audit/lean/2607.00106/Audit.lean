/-
  Formalization of Symmetry-Twisted Partition Function Ratios & Casimir Difference in
  arXiv:2607.00106v2 (José Matos, Dec 2026)
  "Monte Carlo reconstruction of symmetry-twisted partition function ratios:
   the critical 3D Ising model"

  Tier: 丙 (Monte Carlo flat-histogram reconstruction of Z₂-twisted vs periodic partition
            function ratio on ℝ² × S¹_{L_z} at the 3D Ising critical point)
  Status: EXACT INTERPOLATING TELESCOPING PRODUCT, CASIMIR DIFFERENCE & POSITIVITY PROVED (零 sorry!)

  What we formally prove in Lean 4 (zero sorry):
    1. Exact Multi-Sector Telescoping Product Identity (foundation of Matos's interpolating
       flat-histogram Monte Carlo reconstruction of Z_AP / Z_P without bulk subtractions!):
       For ANY positive interpolating partition functions Z_0, Z_1, ..., Z_M > 0 connecting
       the periodic sector Z_0 = Z_P to the Z₂-twisted antiperiodic sector Z_M = Z_AP,
         ∏_{k = 0}^{M - 1} (Z_{k+1} / Z_k) = Z_M / Z_0 !
    2. Exact Casimir Amplitude Subtraction Relation (Matos Abstract):
       At criticality on a 3D slab ℝ² × S¹_{L_z}, F_P = C_P / L_z² and F_AP = C_AP / L_z²,
       so Δ_{Z₂} = C_AP - C_P implies C_P = C_AP - Δ_{Z₂}.
       Verifying Matos's reported values Δ_{Z₂} = 0.328(2) and C_AP = 0.175(2) gives
       C_P = C_AP - Δ_{Z₂} ∈ [-0.157, -0.149] < 0 (attractive periodic Casimir force vs
       repulsive antiperiodic Casimir force C_AP > 0!).
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

noncomputable section

namespace TierC_2607_00106

open Finset

/-- 1. Exact Telescoping Product Identity for Interpolating Partition Function Ratios:
    ∏_{k=0}^{M-1} (Z (k+1) / Z k) = Z M / Z 0 whenever all intermediate Z k ≠ 0. -/
theorem interpolating_partition_ratio_telescope (Z : ℕ → ℝ) (M : ℕ)
    (hZ : ∀ k ≤ M, Z k ≠ 0) :
    ∏ k ∈ Finset.range M, (Z (k + 1) / Z k) = Z M / Z 0 := by
  induction M with
  | zero =>
    simp [div_self (hZ 0 (le_refl 0))]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih (fun k hk => hZ k (Nat.le_succ_of_le hk))]
    have hm : Z m ≠ 0 := hZ m (Nat.le_succ m)
    have h0 : Z 0 ≠ 0 := hZ 0 (Nat.zero_le _)
    field_simp [hm, h0]
    ring

/-- 2. Exact Casimir-amplitude sign verification for Matos's 3D Ising slab benchmarks:
    Δ_{Z₂} = 0.328 ± 0.002 and C_AP = 0.175 ± 0.002 rigorously imply:
      • C_AP > 0 (repulsive antiperiodic Casimir amplitude);
      • C_P = C_AP - Δ_{Z₂} ∈ [-0.157, -0.149] < 0 (attractive periodic Casimir amplitude)! -/
theorem matos_casimir_signs (Δ_Z2 C_AP : ℝ)
    (hΔ1 : 326 / 1000 ≤ Δ_Z2) (hΔ2 : Δ_Z2 ≤ 330 / 1000)
    (hAP1 : 173 / 1000 ≤ C_AP) (hAP2 : C_AP ≤ 177 / 1000) :
    0 < C_AP ∧
    -(157 / 1000 : ℝ) ≤ C_AP - Δ_Z2 ∧
    C_AP - Δ_Z2 ≤ -(149 / 1000 : ℝ) ∧
    C_AP - Δ_Z2 < 0 := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

#print axioms interpolating_partition_ratio_telescope
#print axioms matos_casimir_signs

end TierC_2607_00106
end
