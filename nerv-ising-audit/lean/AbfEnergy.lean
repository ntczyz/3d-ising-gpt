import AbfUpper

open Cubic ColumnEnergy Filter Topology Set
noncomputable section
namespace ABF
variable {N : ℕ} [NeZero N] {K L h a : ℝ}

theorem finite_upper (hN : 3 ≤ N) (hK : 0 < K) (hL : K ≤ L) (hh : 0 < h) (ha : 0 < a) :
    (fieldPeriodicPressure L h N - fieldPeriodicPressure K h N) -
    (fieldPeriodicPressure L 0 N - fieldPeriodicPressure K 0 N) ≤
      (L-K) * (3 * (secN N L h a)^2) := by
  have hstep := step_bound (fun x => fieldPeriodicPressure x 0 N - fieldPeriodicPressure x h N)
    (fun x => dens N x 0 - dens N x h) (-(3 * (secN N L h a)^2))
    (fun x => (dpressure_T N x 0).fun_sub (dpressure_T N x h)) hL (by
      intro x hx
      have hp := hK.trans_le hx.1
      have hi : torusMag N x h ≤ secN N L h a :=
        (mag_mono hN hh hp (hK.trans_le hL) hx.2).trans (lowM N L h ha)
      have hu := (dens_upper N hp.le h).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mag_nn N x hh) hi 2) (by norm_num : (0:ℝ) ≤ 3))
      linarith only [hu])
  linarith only [hstep]

theorem bulk_upper (hK : 0 < K) (hL : K ≤ L) (hh : 0 < h) (ha : 0 < a) :
    (fieldPressure L h - fieldPressure K h) - (fieldPressure L 0 - fieldPressure K 0) ≤
      (L-K) * (3 * (sec L h a)^2) := by
  have hl := hK.le.trans hL
  refine le_of_tendsto_of_tendsto
    (((field_pressure_limit h hl).sub (field_pressure_limit h hK.le)).sub
      ((field_pressure_limit 0 hl).sub (field_pressure_limit 0 hK.le)))
    ((((sec_volume hl h a).pow 2).const_mul 3).const_mul (L-K)) ?_
  filter_upwards [eventually_ge_atTop 3] with N hN
  let : NeZero N := ⟨by omega⟩
  exact finite_upper hN hK hL hh ha

theorem sec_upper (hK : 0 < K) (hh : 0 < h) (ha : 0 < a) :
    energyGain K h ≤ 3 * (sec K h a)^2 := by
  refine le_of_tendsto_of_tendsto
    ((energy_secant_limit hK h).sub (energy_secant_limit hK 0))
    (((sec_temp hK h a).pow 2).const_mul 3) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [← sub_div, div_le_iff₀ ht', mul_comm _ t]
  simpa only [add_sub_cancel_left] using bulk_upper hK (le_add_of_nonneg_right ht'.le) hh ha

theorem energy_upper (hK : 0 < K) (hh : 0 < h) :
    energyGain K h ≤ 3 * (rightMag K h)^2 := by
  refine ge_of_tendsto (((field_sec_right hK.le h).pow 2).const_mul 3) ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact sec_upper hK hh ha

#print axioms finite_upper
#print axioms bulk_upper
#print axioms energy_upper
end ABF