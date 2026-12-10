import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace CliffordGram
open scoped BigOperators

def gap {W : ℕ} (i j : Fin W) := (i.val-j.val) + (j.val-i.val)

private def rankColumn {W : ℕ} (i j : Fin W) : Fin W :=
  ⟨if j.val ≤ i.val then i.val-j.val else j.val, by split <;> omega⟩

private theorem rank_inv {W : ℕ} (i j : Fin W) : rankColumn i (rankColumn i j) = j := by
  apply Fin.ext
  simp only [rankColumn]
  split <;> first | rfl | (split <;> omega)

private def rankPerm {W : ℕ} (i : Fin W) : Equiv.Perm (Fin W) :=
  ⟨rankColumn i, rankColumn i, rank_inv i, rank_inv i⟩

private theorem gap_le_rank {W : ℕ} (i j : Fin W) : gap i j ≤ ((rankPerm i) j).val := by
  change gap i j ≤ (rankColumn i j).val
  change (i.val-j.val)+(j.val-i.val) ≤ (if j.val ≤ i.val then i.val-j.val else j.val)
  split <;> omega

theorem row_bound {K : Type*} [NormedField K] {W : ℕ} (G : Matrix (Fin W) (Fin W) K)
    (bound : ∀ i j, i ≠ j → ‖G i j‖ ≤ (2:ℝ)^(gap i j) / 2^W) (i : Fin W) :
    (∑ j ∈ Finset.univ.erase i, ‖G i j‖) < 1 := by
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i, (2:ℝ)^((rankPerm i) j).val / 2^W := by
      apply Finset.sum_le_sum
      intro j hj
      have h := bound i j (Finset.ne_of_mem_erase hj).symm
      exact h.trans (div_le_div_of_nonneg_right
        (pow_le_pow_right (by norm_num) (gap_le_rank i j)) (by positivity))
    _ ≤ ∑ j : Fin W, (2:ℝ)^((rankPerm i) j).val / 2^W :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by intros; positivity)
    _ = ∑ j : Fin W, (2:ℝ)^j.val / 2^W :=
      Equiv.sum_comp (rankPerm i) (fun j : Fin W => (2:ℝ)^j.val / 2^W)
    _ = ((2:ℝ)^W-1)/2^W := by
      rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range]
      have h := geom_sum_mul (2:ℝ) W
      norm_num at h
      rw [h]
    _ < 1 := by apply (div_lt_one (by positivity)).2; linarith

theorem det_ne_zero {K : Type*} [NormedField K] {W : ℕ} (G : Matrix (Fin W) (Fin W) K)
    (diag : ∀ i, G i i = 1)
    (bound : ∀ i j, i ≠ j → ‖G i j‖ ≤ (2:ℝ)^(gap i j) / 2^W) : G.det ≠ 0 := by
  classical
  intro hz
  have hk := LinearMap.bot_lt_ker_of_det_eq_zero (f := Matrix.toLin' G)
    (by rwa [LinearMap.det_toLin'])
  obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne_of_gt hk)
  have hvec : G.mulVec v = 0 := hv
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hn
  haveI : Nonempty (Fin W) := ⟨t⟩
  obtain ⟨i, _, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => ‖v j‖)
  have hle (j : Fin W) : ‖v j‖ ≤ ‖v i‖ :=
    hmax ▸ Finset.le_sup' (fun j => ‖v j‖) (Finset.mem_univ j)
  have hpos : 0 < ‖v i‖ := (norm_pos_iff.mpr ht).trans_le (hle t)
  have hzero : ∑ j, G i j * v j = 0 := congrFun hvec i
  have heq : ∑ j ∈ Finset.univ.erase i, G i j * v j = -v i := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hzero, diag]; simp
  have hnum : ‖v i‖ ≤ (∑ j ∈ Finset.univ.erase i, ‖G i j‖) * ‖v i‖ := by
    calc
      _ = ‖∑ j ∈ Finset.univ.erase i, G i j * v j‖ := by rw [heq, norm_neg]
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖G i j * v j‖ := norm_sum_le _ _
      _ ≤ _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ => (norm_mul _ _).le.trans
          (mul_le_mul_of_nonneg_left (hle j) (norm_nonneg _))
  have hstrict := mul_lt_mul_of_pos_right (row_bound G bound i) hpos
  rw [one_mul] at hstrict
  exact (not_le_of_gt hstrict) hnum

#print axioms row_bound
#print axioms det_ne_zero
end CliffordGram
