import AbfEnergy

open Cubic Filter Topology Set
noncomputable section
namespace ABF
variable {K h : ℝ}

theorem dmag (hK : 0 ≤ K) (h : ℝ) :
    HasDerivWithinAt (fieldPressure K) (rightMag K h) (Ioi h) h := by
  have hd := (field_convex hK).hasDerivWithinAt_rightDeriv_of_mem_interior
    (show h ∈ interior (univ : Set ℝ) by simp)
  rw [derivWithin_Ioi_eq_Ici] at hd
  exact hd

theorem right_slope_anti {f : ℝ → ℝ} {d : ℝ} (hf : AntitoneOn f (Ioi 0))
    (hh : 0 < h) (hd : HasDerivWithinAt f d (Ioi h) h) : d ≤ 0 := by
  refine le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : h < x := hx
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hf hh (hh.trans hx') hx'.le)) (sub_nonneg.mpr hx'.le)

theorem mag_gain (hK : 0 ≤ K) (hh : 0 < h) :
    Real.sinh h * rightMag K h ≤ 2 * Real.cosh h * gain K h := by
  have ph := Real.sinh_pos_iff.mpr hh
  have d : HasDerivWithinAt (fun x : ℝ => Real.sinh x ^ 2)
      (2 * Real.sinh h * Real.cosh h) (Ioi h) h := by
    simpa using ((Real.hasDerivAt_sinh h).fun_pow 2).hasDerivWithinAt (s := Ioi h)
  have hf := right_slope_anti (gain_ratio_anti hK) hh
    (((dmag hK h).sub_const (fieldPressure K 0)).fun_div d (sq_pos_of_pos ph).ne')
  rw [div_le_iff₀ (by positivity), zero_mul] at hf
  apply le_of_mul_le_mul_left _ ph
  unfold gain
  linarith only [hf]

def invSlope (K h : ℝ) := (Real.sinh h)^2 * energyGain K h / (2 * gain K h ^ 2)

theorem invSlope_bound (hK : 0 < K) (hh : 0 < h) :
    invSlope K h ≤ 6 * (Real.cosh h)^2 := by
  have hw : 0 < gain K h := sub_pos.mpr (pressure_gain hK.le hh)
  have hm := mul_pos (Real.sinh_pos_iff.mpr hh) (rightMag_pos hK.le hh)
  have hc := pow_le_pow_left₀ hm.le (mag_gain hK.le hh) 2
  have hu := mul_le_mul_of_nonneg_left (energy_upper hK hh) (sq_nonneg (Real.sinh h))
  rw [invSlope,div_le_iff₀ (by positivity)]
  linarith only [hu,hc]

theorem deriv_inverse (hK : 0 < K) (hh : 0 < h) :
    HasDerivWithinAt (fun x => -invGain x h) (invSlope K h) (Ici K) K := by
  have hp : HasDerivWithinAt (fun x => gain x h) (energyGain K h) (Ici K) K :=
    ((rightEnergy_hasDeriv hK h).fun_sub (rightEnergy_hasDeriv hK 0)).Ici_of_Ioi
  have hw : 0 < gain K h := sub_pos.mpr (pressure_gain hK.le hh)
  have hd := ((hasDerivWithinAt_const K (Ici K) ((Real.sinh h)^2)).fun_div
    (hp.const_mul 2) (show 2 * gain K h ≠ 0 by positivity)).neg
  rw [show invSlope K h =
    -((0 * (2 * gain K h) - (Real.sinh h)^2 * (2 * energyGain K h)) / (2 * gain K h)^2) by
      unfold invSlope; ring]
  exact hd

#print axioms mag_gain
#print axioms invSlope_bound
#print axioms deriv_inverse
end ABF