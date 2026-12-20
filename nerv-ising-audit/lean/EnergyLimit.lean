import EnergyScale

open Cubic Filter Topology Set
noncomputable section
namespace ColumnEnergy
variable {K L u h : ℝ}

theorem pressure_bulk_jump (hK : 0 < K) (hKL : K ≤ L) (hu : 0 ≤ u) (huh : u ≤ h) :
    3 * loss L h * (L-K) * (fieldPressure K h - fieldPressure K u) ≤
      (fieldPressure L h - fieldPressure K h) - (fieldPressure L u - fieldPressure K u) := by
  have hL : 0 ≤ L := hK.le.trans hKL
  apply le_of_tendsto_of_tendsto
    (((field_pressure_limit h hK.le).sub (field_pressure_limit u hK.le)).const_mul
      (3 * loss L h * (L-K)))
    (((field_pressure_limit h hL).sub (field_pressure_limit h hK.le)).sub
      ((field_pressure_limit u hL).sub (field_pressure_limit u hK.le)))
  filter_upwards [eventually_ge_atTop 3] with N hN
  let : NeZero N := ⟨by omega⟩
  exact pressure_jump hN hK hKL hu huh

theorem energy_increment (hK : 0 < K) (hu : 0 ≤ u) (huh : u ≤ h) :
    3 * loss K h * (fieldPressure K h - fieldPressure K u) ≤
      rightEnergy K h - rightEnergy K u := by
  have losslim : Tendsto (fun t : ℝ => loss (K+t) h) (𝓝[>] 0) (𝓝 (loss K h)) := by
    have c : Continuous (fun t : ℝ => loss (K+t) h) := by unfold loss; fun_prop
    have a := c.tendsto 0
    simp only [add_zero] at a
    exact a.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto
    ((losslim.const_mul 3).mul_const (fieldPressure K h - fieldPressure K u))
    ((energy_secant_limit hK h).sub (energy_secant_limit hK u)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hh := pressure_bulk_jump hK (le_add_of_nonneg_right ht'.le) hu huh
  rw [← sub_div, le_div_iff₀ ht']
  linarith only [hh]

theorem pressure_strict (hK : 0 ≤ K) (hu : 0 ≤ u) (huh : u < h) :
    fieldPressure K u < fieldPressure K h := by
  rcases hu.eq_or_lt with he | hp
  · subst u
    exact pressure_gain hK huh
  have hh := hp.trans huh
  have hstep := lt_of_lt_of_le (mul_lt_mul_of_pos_left huh (secant_pos hK hp))
    (mul_le_mul_of_nonneg_right (secant_mono hK hp hh huh.le) hh.le)
  rw [secantP,secantP,div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hh.ne'] at hstep
  linarith

theorem gain_strict (hK : 0 < K) : StrictMonoOn (energyGain K) (Ici 0) := by
  intro v hv w _ hvw
  have hp := mul_pos (mul_pos (by norm_num : (0:ℝ) < 3) (loss_pos K w))
    (sub_pos.mpr (pressure_strict hK.le hv hvw))
  exact sub_lt_sub_right (sub_pos.mp (hp.trans_le (energy_increment hK hv hvw.le))) _

theorem gain_pos (hK : 0 < K) (hh : 0 < h) : 0 < energyGain K h := by
  have hi := gain_strict hK (mem_Ici.mpr le_rfl) (mem_Ici.mpr hh.le) hh
  simpa only [energyGain, sub_self] using hi

theorem gain_mono_field (hK : 0 < K) : MonotoneOn (energyGain K) (Ioi 0) :=
  (gain_strict hK).monotoneOn.mono Ioi_subset_Ici_self

theorem local_bound (hK : 0 < K) (hh : 0 < h) (hu : h ≤ 6) :
    3 * Real.exp (-(12 * (K+1))) * gain K h ≤ energyGain K h := by
  have he : Real.exp (-(12 * (K+1))) ≤ loss K h :=
    Real.exp_le_exp.mpr (by linarith)
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 3)) (sub_nonneg.mpr (pressure_gain hK.le hh).le))
    (energy_increment hK le_rfl hh.le)

#print axioms pressure_bulk_jump
#print axioms energy_increment
#print axioms pressure_strict
#print axioms gain_strict
#print axioms gain_pos
#print axioms gain_mono_field
#print axioms local_bound
end ColumnEnergy
