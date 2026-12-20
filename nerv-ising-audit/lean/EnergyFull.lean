import EnergyLimit
import Columns

open Cubic ColumnAudit Filter Topology Set
noncomputable section
namespace ColumnEnergy

/-- The field and coupling limits are taken in the order specified by the four differences.
    This proves the equivalence of the convergence tests, not their convergence. -/
theorem outer_iff {K : ℝ} (hK : 0 < K) (b : ℝ) :
    HasPower (energyGain K) b ↔ Tendsto (outer K) atTop (𝓝 b) :=
  outer_iff_of_monotone hK (gain_mono_field hK) (fun _ h => gain_pos hK h)

theorem outer_at_onset (b : ℝ) :
    HasPower (energyGain onset) b ↔ Tendsto (outer onset) atTop (𝓝 b) :=
  outer_iff onset_pos b

theorem inner_positive {K : ℝ} (hK : 0 < K) (j : ℕ) :
    0 < limUnder atTop (four K (mesh j)) := by
  rw [(four_limit hK _).limUnder_eq]
  exact gain_pos hK (Real.exp_pos _)

theorem physical_energy_criterion {K : ℝ} (hK : 0 < K) (b : ℝ) :
    HasPower (energyGain K) b ↔ scaleAgreeAt (powerIndex (energyGainSeries K)) b := by
  apply energy_criterion hK
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact gain_pos hK hh

theorem coupled_at_onset (a b : ℝ) :
    (HasPower (gain onset) (1+a) ∧ HasPower (energyGain onset) b) ↔
      (agreeAt (deltaSamples onset) a ∧ Tendsto (outer onset) atTop (𝓝 b)) :=
  and_congr ((pressure_power_iff onset_pos.le).trans (delta_criterion onset_pos.le))
    (outer_at_onset b)

#print axioms outer_iff
#print axioms outer_at_onset
#print axioms inner_positive
#print axioms physical_energy_criterion
#print axioms coupled_at_onset

end ColumnEnergy
