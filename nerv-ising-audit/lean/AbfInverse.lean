import AbfRatio

open Cubic ColumnAudit Filter Topology Set
noncomputable section
namespace ABF
variable {K L h : ℝ}

theorem coupling_cont (hK : 0 < K) (L h : ℝ) :
    ContinuousOn (fun x => fieldPressure x h) (Icc K L) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have hi : x ∈ interior (Ici (0 : ℝ)) := by rw [interior_Ici]; exact hK.trans_le hx.1
  exact continuousAt_iff_continuous_left'_right'.mpr
    ⟨((coupling_convex h).hasDerivWithinAt_leftDeriv_of_mem_interior hi).continuousWithinAt,
    (rightEnergy_hasDeriv (hK.trans_le hx.1) h).continuousWithinAt⟩

theorem inv_cont (hK : 0 < K) (L : ℝ) (hh : 0 < h) :
    ContinuousOn (fun x => -invGain x h) (Icc K L) := by
  unfold invGain
  refine (continuousOn_const.div (continuousOn_const.mul
    ((coupling_cont hK L h).sub (coupling_cont hK L 0))) ?_).neg
  intro x hx
  exact (mul_pos (by norm_num) (sub_pos.mpr (pressure_gain (hK.le.trans hx.1) hh))).ne'

theorem inverse_chord (hK : 0 < K) (hL : K ≤ L) (hh : 0 < h) :
    invGain K h ≤ invGain L h + 6 * Real.cosh h ^ 2 * (L-K) := by
  let c := 6 * Real.cosh h ^ 2
  let b (x : ℝ) := -invGain K h + c * (x-K)
  have hb : ContinuousOn b (Icc K L) := by unfold b; fun_prop
  have hd (x : ℝ) (_ : x ∈ Ico K L) : HasDerivWithinAt b c (Ici x) x := by
    simpa only [mul_one] using!
      ((((hasDerivAt_id' x).sub_const K).const_mul c).const_add (-invGain K h)).hasDerivWithinAt
  have hu : -invGain L h ≤ b L := image_le_of_deriv_right_le_deriv_boundary
    (f' := fun x => invSlope x h) (B' := fun _ => c)
    (inv_cont hK L hh) (fun _ hx => deriv_inverse (hK.trans_le hx.1) hh)
    (by simp [b]) hb hd (fun _ hx => invSlope_bound (hK.trans_le hx.1) hh) (right_mem_Icc.mpr hL)
  unfold b c at hu
  linarith only [hu]

theorem inverse_lipschitz (hK : 0 < K) (hL : K ≤ L) :
    inverseResponse K ≤ inverseResponse L + 6 * (L-K) := by
  have cl : Tendsto Real.cosh (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.continuous_cosh.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hc := ((cl.pow 2).const_mul 6).mul_const (L-K)
  rw [one_pow,mul_one] at hc
  refine le_of_tendsto_of_tendsto (inverse_limit hK.le)
    ((inverse_limit (hK.le.trans hL)).add hc) ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact inverse_chord hK hL hv

theorem inverse_onset : inverseResponse onset = 0 := by
  apply le_antisymm _ (inverseResponse_nonneg onset_pos.le)
  by_contra! hp
  let L := onset + inverseResponse onset / 12
  have hl : onset < L := by unfold L; linarith
  have hz := ordered_inverse_zero (onset_pos.le.trans hl.le) (above_onset ordered_nonempty hl)
  have hh := inverse_lipschitz onset_pos hl.le
  rw [hz] at hh
  unfold L at hh
  linarith only [hp,hh]

theorem subcritical_upper (hK : 0 < K) (hL : K ≤ onset) :
    inverseResponse K ≤ 6 * (onset - K) := by
  simpa only [inverse_onset,zero_add] using inverse_lipschitz hK hL

#print axioms inverse_chord
#print axioms inverse_lipschitz
#print axioms inverse_onset
#print axioms subcritical_upper
end ABF