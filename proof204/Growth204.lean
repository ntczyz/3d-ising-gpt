import Corners204

namespace Rim204
open Finset PowerSeries Filter
open scoped BigOperators Classical
noncomputable section

/-- Every part size d may be skipped or used once, in just one of the
    colors. Total mass up to degree n+d thus at least doubles. -/
theorem add_factor (p : Counts) (d n : ℕ) (hd : 0 < d) :
    2 * tally p 1 n ≤ tally (factor d * p) 1 (n+d) := by
  rw [tally_product]
  let f := fun i => wt (factor d) 1 i * tally p 1 (n+d-i)
  have sub : ({0,d} : Finset ℕ) ⊆ range (n+d+1) := by
    intro i hi
    simp at hi
    rw [mem_range]
    omega
  have le := sum_le_sum_of_subset_of_nonneg (f := f) sub
    (fun i _ _ => mul_nonneg (wt_nonneg _ zero_le_one _) (tally_nonneg _ zero_le_one _))
  refine le_trans ?_ le
  rw [sum_pair (ne_of_lt hd)]
  simp only [f,wt,factor,coeff_mk,dvd_zero,dvd_refl,if_true,Nat.cast_one,one_pow,
    one_mul,Nat.sub_zero,Nat.add_sub_cancel,two_mul]
  exact add_le_add (tally_mono p zero_le_one (Nat.le_add_right _ _)) le_rfl

lemma keep_colors (p : Counts) (d t n : ℕ) :
    tally p 1 n ≤ tally (addColors d p t) 1 n := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [addColors,tally_product]
    let f := fun i => wt (factor d) 1 i * tally (addColors d p t) 1 (n-i)
    apply le_trans _ (single_le_sum (f:=f)
      (fun _ _ => mul_nonneg (wt_nonneg _ zero_le_one _) (tally_nonneg _ zero_le_one _))
        (mem_range.mpr (show 0<n+1 by omega)))
    simpa [f,wt,factor] using ih

lemma doubling (m : ℕ) : (2:ℝ)^m ≤ tally (corners m) 1 (m^2) := by
  induction m with
  | zero => simp [tally,wt,corners,theta]
  | succ m ih =>
    rw [pow_succ',corners]
    have stay := keep_colors (corners m) (m+1) 3 (m^2)
    have step := add_factor (addColors (m+1) (corners m) 3) (m+1) (m^2) (by omega)
    rw [show addColors (m+1) (corners m) 4 =
      factor (m+1)*addColors (m+1) (corners m) 3 by rfl]
    exact (mul_le_mul_of_nonneg_left (ih.trans stay) (by norm_num : (0:ℝ) ≤ 2)).trans
      (step.trans (tally_mono _ zero_le_one (by nlinarith)))

theorem deficit_growth (m : ℕ) :
    (2:ℝ)^m ≤ ∑ i ∈ range (m^2+1), (deficit i:ℝ) := by
  have inc : Monotone (fun t => tally (corners t) 1 (m^2)) := by
    apply monotone_nat_of_le_succ
    intro t
    exact keep_colors (corners t) (t+1) 4 (m^2)
  have g : (2:ℝ)^m ≤ tally (corners (m^2)) 1 (m^2) :=
    (doubling m).trans (inc (Nat.le_self_pow (by decide : 2 ≠ 0) m))
  rw [←full_partial] at g
  simpa only [one_pow,mul_one] using g

theorem exceeds (C : ℝ) (hc : 0 < C) (D : ℕ) :
    ∃ N : ℕ, C*((N:ℝ)+1)^D < ∑ k ∈ range (N+1), (deficit k:ℝ) := by
  let A := C*2^D
  have ha : 0 < A := by dsimp [A]; positivity
  have h := tendsto_pow_const_div_const_pow_of_one_lt (2*D) (show (1:ℝ)<2 by norm_num)
  obtain ⟨L,hL⟩ := eventually_atTop.1 (h.eventually
    (gt_mem_nhds (show 0 < 1/A from one_div_pos.mpr ha)))
  let m := L+1
  have g : (m:ℝ)^(2*D) / 2 ^ m < 1/A := hL m (by dsimp [m]; omega)
  rw [div_lt_div_iff (by positivity) ha,one_mul] at g
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by dsimp [m]; omega)
  refine ⟨m^2,lt_of_lt_of_le ?_ (deficit_growth m)⟩
  rw [Nat.cast_pow]
  calc
    _ ≤ C*(2*(m:ℝ)^2)^D := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      exact pow_le_pow_left (by positivity) (by nlinarith) D
    _ = (m:ℝ)^(2*D) * A := by
      dsimp only [A]
      rw [pow_mul,mul_pow]
      ring
    _ < _ := g

#print axioms add_factor
#print axioms keep_colors
#print axioms doubling
#print axioms deficit_growth
#print axioms exceeds
end
end Rim204
