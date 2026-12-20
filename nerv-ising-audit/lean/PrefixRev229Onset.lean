import PrefixRev229Cluster
import AbfPoint
import AbfEnergy

open Cubic ColumnAudit Filter Topology
noncomputable section
namespace Rev229

theorem actualEstimates {K : ℝ} (p : onset ≤ K) : TwoEstimates K 3 := by
  intro h hh _
  exact ⟨ABF.ordered_bound p hh,ABF.energy_upper (onset_pos.trans_le p) hh⟩

theorem criticalJoint {a b : ℝ} {ι : Type} {l : Filter ι} [l.NeBot]
    {s : ι → ℝ} (t : Tendsto s l (𝓝[>] 0))
    (m : Tendsto (powerIndex (rightMag onset) ∘ s) l (𝓝 a))
    (e : Tendsto (powerIndex (energyGain onset) ∘ s) l (𝓝 b)) :
    2*a ≤ b ∧ b ≤ 1-a ∧ a ≤ 1/3 :=
  responseCluster onset_pos (by norm_num : (0:ℝ) < 3) (actualEstimates le_rfl) t m e

theorem criticalSamples {a b : ℝ}
    (m : agreeAt (deltaSamples onset) a) (e : Tendsto (outer onset) atTop (𝓝 b)) :
    2*a ≤ b ∧ b ≤ 1-a ∧ a ≤ 1/3 ∧ 2*a ≤ (1+a)-b :=
  sampleBounds (by norm_num) (actualEstimates le_rfl) m e

theorem criticalReal {u b : ℝ}
    (m : HasPower (gain onset) u) (e : HasPower (energyGain onset) b) :
    2*u-2 ≤ b ∧ b ≤ 2-u ∧ u ≤ 4/3 := by
  have s : HasPower (rightMag onset) (u-1) := by
    apply (pressure_power_iff onset_pos.le).mp
    rw [show 1+(u-1) = u by ring]
    exact m
  obtain ⟨h1,h2,h3⟩ := fieldPowerBounds onset_pos (by norm_num) (actualEstimates le_rfl) s e
  exact ⟨by linarith only [h1],by linarith only [h2],by linarith only [h3]⟩

#print axioms actualEstimates
#print axioms criticalJoint
#print axioms criticalSamples
#print axioms criticalReal

end Rev229
