import Pool205

namespace Stack205
open Real Finset Filter
open scoped Topology BigOperators
noncomputable section

/-- The index k starts at zero but marks k+1 *extra* components. -/
theorem geometric_multi (a : ℕ → ℝ) (s : ℕ) (t W : ℝ) (ht : 0 ≤ t)
    (hu : t ≤ 1/2) (hw : 0 ≤ W) (ha : ∀ k < s, a k ≤ W*t^(k+1)) :
    ∑ k ∈ range s, a k ≤ 2*W*t := by
  refine (sum_le_sum (s:=range s) (fun k hk => ha k (mem_range.mp hk))).trans ?_
  have le : (∑ k ∈ range s, t^k) ≤ 2 := by
    have mult := geom_sum_mul_neg t s
    have pos : 0 ≤ ∑ k ∈ range s, t^k := sum_nonneg (fun _ _ => pow_nonneg ht _)
    nlinarith [pow_nonneg ht s]
  simp_rw [pow_succ]
  rw [← mul_sum,←sum_mul]
  nlinarith only [mul_le_mul_of_nonneg_left le (mul_nonneg hw ht)]

/-- Nonvanishing survives the entire stack correction, allowing
    complex phases. The quantities here are already normalized. -/
theorem stack_limit {F : Type*} [NormedField F] {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (a b : ℕ → F) {x : F} (lim : Tendsto a atTop (𝓝 x))
    (layers : ∀ᶠ r : ℕ in atTop, ∃ s : ℕ, ∃ u : ℕ → ℝ,
      ‖b r - a r‖ ≤ ∑ k ∈ range s, u k ∧
      ∀ k < s, u k ≤ C*(ratio c C (2*r))^(k+1)) :
    Tendsto b atTop (𝓝 x) := by
  have dbl : Tendsto (fun r : ℕ => 2*r) atTop atTop := by
    apply tendsto_atTop_mono (f := fun r : ℕ => r) _ tendsto_id
    intro r
    dsimp only
    omega
  have shrink : Tendsto (fun r : ℕ => ratio c C (2*r)) atTop (𝓝 0) :=
    (ratio_zero hc C).comp dbl
  have hi := shrink.const_mul (2*C)
  rw [mul_zero] at hi
  have tail : Tendsto (fun r => ‖b r - a r‖) atTop (𝓝 0) := by
    refine squeeze_zero' (eventually_of_forall fun r => norm_nonneg _) ?_ hi
    filter_upwards [layers,shrink.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))]
      with r hr ht
    obtain ⟨s,u,le,hu⟩ := hr
    exact le.trans (geometric_multi u s _ C (by unfold ratio; positivity) ht.le hC hu)
  have close := tendsto_zero_iff_norm_tendsto_zero.mpr tail
  simpa only [sub_add_cancel,zero_add] using close.add lim

theorem even_visible {F : Type*} [NormedField F] {b : ℕ → F} {x : F}
    (h : x ≠ 0) (lim : Tendsto b atTop (𝓝 x)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ ‖b n‖ := by
  have hp := norm_pos_iff.mpr h
  refine ⟨‖x‖/2,by positivity,?_⟩
  filter_upwards [lim.norm.eventually (lt_mem_nhds (show ‖x‖/2 < ‖x‖ by linarith))]
    with n hn
  exact hn.le

#print axioms geometric_multi
#print axioms stack_limit
#print axioms even_visible
end
end Stack205
