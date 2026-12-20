import PrefixRev229Fifth

open Cubic ColumnEnergy ColumnAudit Filter Real Topology
noncomputable section
namespace Rev229

def MeterLaw : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
    rightMag onset h ^ 5 ≤ D*h ∧ h^4 ≤ D * energyGain onset h ^ 5 ∧
    gain onset h ^ 5 ≤ D*h^6 ∧ gapRatio h ^ 5 ≤ D^2*h^2

theorem takeMeter : Supply → MeterLaw := by
  intro s
  obtain ⟨B,b,u⟩ := takeBox s
  let E := (2812*(B+1))^5
  let T := multiplier onset
  let D := E+T^5*E
  have w : 0 < E := by unfold E; positivity
  have t : 0 < T := multiplierPos onset_pos
  have d : 0 < D := by unfold D; positivity
  refine ⟨D,d,?_⟩
  intro h p r
  have y : rightMag onset h ^ 5 ≤ E*h :=
    fifthMag (show 1 ≤ B+1 by linarith) (fun j => (u j).trans (by linarith)) p r
  have g : rightMag onset h ^ 5 ≤ D*h := y.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity : 0 ≤ T^5*E)) p.le)
  have a := ColumnEnergy.gain_pos onset_pos p
  have f : h^4 ≤ D * energyGain onset h ^ 5 := by
    have q := pow_le_pow_left₀ p.le (removeGain onset_pos p r
      (actualEstimates le_rfl h p r).1) 5
    rw [mul_pow,mul_pow] at q
    have k := mul_le_mul_of_nonneg_left y
      (show 0 ≤ T^5 * energyGain onset h ^ 5 by positivity)
    have e : T^5*E ≤ D := le_add_of_nonneg_left w.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right e (pow_nonneg a.le 5))
    apply le_of_mul_le_mul_right _ p
    exact (q.trans k).trans_eq (by ring)
  have z : gain onset h ^ 5 ≤ D*h^6 := by
    have v := pow_le_pow_left₀ (sub_pos.mpr (pressure_gain onset_pos.le p)).le
      (ABF.gain_mag onset_pos.le p) 5
    rw [mul_pow] at v
    exact (v.trans (mul_le_mul_of_nonneg_left g (pow_nonneg p.le 5))).trans_eq (by ring)
  refine ⟨g,f,z,?_⟩
  rw [gapRatio,div_pow,div_le_iff₀ (pow_pos a 5)]
  refine z.trans ?_
  linarith only [mul_le_mul_of_nonneg_left f (show 0 ≤ D*h^2 by positivity)]

#print axioms takeMeter

end Rev229
