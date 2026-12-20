import AbfRect

open Cubic ColumnEnergy Filter Topology Set
noncomputable section
namespace ABF
variable {K L h s a : ℝ}

theorem sec_pos (hK : 0 ≤ K) (hh : 0 ≤ h) (ha : 0 < a) :
    0 < sec K h a :=
  div_pos (sub_pos.mpr (pressure_strict hK hh (lt_add_of_pos_right _ ha))) ha

theorem sec_volume (hK : 0 ≤ K) (h a : ℝ) :
    Tendsto (fun N => secN N K h a) atTop (𝓝 (sec K h a)) :=
  ((field_pressure_limit (h+a) hK).sub (field_pressure_limit h hK)).div_const a

theorem pf_volume (hK : 0 ≤ K) (h s : ℝ) :
    Tendsto (fun N => product N h s K) atTop
      (𝓝 (K * (fieldPressure K h - fieldPressure K s))) :=
  ((field_pressure_limit h hK).sub (field_pressure_limit s hK)).const_mul K

theorem bulk_rectangle (hK : 0 < K) (hL : K ≤ L)
    (hs : 0 < s) (ha : 0 < a) (hah : s+a ≤ h) :
    (L-K) * (h / sec L h a - (s+a) / sec K s a) ≤
      L * (fieldPressure L h - fieldPressure L s) -
      K * (fieldPressure K h - fieldPressure K s) := by
  have hl := hK.le.trans hL
  have hh := (add_pos hs ha).trans_le hah
  refine le_of_tendsto_of_tendsto
    (((tendsto_const_nhds.div (sec_volume hl h a) (sec_pos hl hh.le ha).ne').sub
      (tendsto_const_nhds.div (sec_volume hK.le s a) (sec_pos hK.le hs.le ha).ne')).const_mul (L-K))
    ((pf_volume hl h s).sub (pf_volume hK.le h s)) ?_
  filter_upwards [eventually_ge_atTop 3] with N hN
  let : NeZero N := ⟨by omega⟩
  exact finite_rectangle hN hK hL hs ha hah

theorem shift_right (x : ℝ) : Tendsto (fun t => x+t) (𝓝[>] 0) (𝓝[>] x) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [add_zero] using hi.const_add x
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact lt_add_of_pos_right x ht

theorem field_sec_right (hK : 0 ≤ K) (h : ℝ) :
    Tendsto (sec K h) (𝓝[>] 0) (𝓝 (rightMag K h)) := by
  have hd := (field_convex hK).hasDerivWithinAt_rightDeriv_of_mem_interior
    (show h ∈ interior (univ : Set ℝ) by simp)
  rw [derivWithin_Ioi_eq_Ici] at hd
  have hl := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd
  simpa only [Function.comp_def,slope_def_field,add_sub_cancel_left,sec,rightMag]
    using! hl.comp (shift_right h)

theorem temp_cont (hK : 0 < K) (h : ℝ) :
    Tendsto (fun t => fieldPressure (K+t) h) (𝓝[>] 0) (𝓝 (fieldPressure K h)) :=
  (rightEnergy_hasDeriv hK h).continuousWithinAt.tendsto.comp (shift_right K)

theorem sec_temp (hK : 0 < K) (h a : ℝ) :
    Tendsto (fun t => sec (K+t) h a) (𝓝[>] 0) (𝓝 (sec K h a)) :=
  ((temp_cont hK (h+a)).sub (temp_cont hK h)).div_const a

private theorem expand_step {A B C D z t : ℝ} (ht : 0 < t)
    (hb : (K+t-K) * z ≤ (K+t) * (A-C) - K * (B-D)) :
    z ≤ K * ((A-B)/t - (C-D)/t) + (A-C) := by
  rw [← sub_div, ← mul_div_assoc, div_add' _ _ _ ht.ne', le_div_iff₀ ht]
  linarith only [hb]

theorem temperature_limit (hK : 0 < K) (hs : 0 < s) (ha : 0 < a) (hah : s+a ≤ h) :
    h / sec K h a - (s+a) / sec K s a ≤
      K * (rightEnergy K h - rightEnergy K s) + (fieldPressure K h - fieldPressure K s) := by
  have hh := (add_pos hs ha).trans_le hah
  refine le_of_tendsto_of_tendsto
    ((tendsto_const_nhds.div (sec_temp hK h a) (sec_pos hK.le hh.le ha).ne').sub
      tendsto_const_nhds)
    ((((energy_secant_limit hK h).sub (energy_secant_limit hK s)).const_mul K).add
      ((temp_cont hK h).sub (temp_cont hK s))) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact expand_step ht (bulk_rectangle hK (le_add_of_nonneg_right (le_of_lt ht)) hs ha hah)

theorem two_fields (hK : 0 < K) (hs : 0 < s) (hsh : s < h) :
    h / rightMag K h - s / rightMag K s ≤
      K * (energyGain K h - energyGain K s) + (fieldPressure K h - fieldPressure K s) := by
  have hh := hs.trans hsh
  have hv := (shift_right s).mono_right (nhdsWithin_le_nhds (s := Ioi s))
  rw [energyGain,energyGain,sub_sub_sub_cancel_right]
  refine le_of_tendsto ((tendsto_const_nhds.div (field_sec_right hK.le h)
    (rightMag_pos hK.le hh).ne').sub (hv.div (field_sec_right hK.le s)
    (rightMag_pos hK.le hs).ne')) ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hsh)] with a ha
  exact temperature_limit hK hs ha.1 (by linarith [ha.2])

#print axioms bulk_rectangle
#print axioms field_sec_right
#print axioms temperature_limit
#print axioms two_fields
end ABF
