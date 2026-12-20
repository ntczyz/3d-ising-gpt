import AbfInverse

open Cubic ColumnAudit ColumnEnergy Filter Topology Set
noncomputable section
namespace ABF
variable {K L h : ℝ}

theorem gain_mag (hK : 0 ≤ K) (hh : 0 < h) : gain K h ≤ h * rightMag K h := by
  rw [mul_comm]
  exact (div_le_iff₀ hh).mp (secant_le_rightDeriv (field_convex hK) hh)

theorem h_over_mag (hK : 0 ≤ K) (hh : 0 < h) :
    h / rightMag K h ≤ 2 * invGain K h := by
  have hm := rightMag_pos hK hh
  have hw := sub_pos.mpr (pressure_gain hK hh)
  have he := mul_le_mul_of_nonneg_left (gain_mag hK hh) hh.le
  have hs := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hh.le (Real.self_le_sinh_iff.mpr hh.le) 2) hm.le
  rw [invGain,← mul_div_assoc,div_le_div_iff₀ hm (mul_pos (by norm_num) hw)]
  unfold gain at he
  linarith only [he,hs]

theorem zero_ratio {K : ℝ} (hK : 0 ≤ K) (hz : inverseResponse K = 0) :
    Tendsto (fun h => h / rightMag K h) (𝓝[>] 0) (𝓝 0) := by
  have hu := (inverse_limit hK).const_mul 2
  rw [hz,mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hxp : 0 < x := hx
    exact (div_pos hxp (rightMag_pos hK hxp)).le
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact h_over_mag hK hx

theorem onset_zero_ratio : Tendsto (fun h => h / rightMag onset h) (𝓝[>] 0) (𝓝 0) :=
  zero_ratio onset_pos.le inverse_onset

theorem abf_bulk (hK : 0 < K) (hh : 0 < h) :
    h / rightMag K h ≤ K * energyGain K h + gain K h + 2 * inverseResponse K := by
  refine ge_of_tendsto (((inverse_limit hK.le).const_mul 2).const_add
    (K * energyGain K h + gain K h)) ?_
  filter_upwards [Ioo_mem_nhdsGT hh] with s hs
  have hm := h_over_mag hK.le hs.1
  have ha := two_fields hK hs.1 hs.2
  have hp := pressure_gain hK.le hs.1
  have he := mul_pos hK (gain_pos hK hs.1)
  unfold gain
  linarith only [hm,ha,hp,he]

theorem onset_bound (hh : 0 < h) :
    h / rightMag onset h ≤ onset * energyGain onset h + gain onset h := by
  simpa only [inverse_onset,mul_zero,add_zero] using abf_bulk onset_pos hh

theorem ordered_bound (hK : onset ≤ K) (hh : 0 < h) :
    h / rightMag K h ≤ K * energyGain K h + gain K h := by
  have hp := onset_pos.trans_le hK
  have hz := le_antisymm ((inverse_anti onset_pos.le hK).trans inverse_onset.le)
    (inverseResponse_nonneg hp.le)
  simpa only [hz,mul_zero,add_zero] using abf_bulk hp hh

#print axioms h_over_mag
#print axioms onset_zero_ratio
#print axioms abf_bulk
#print axioms onset_bound
#print axioms ordered_bound
end ABF