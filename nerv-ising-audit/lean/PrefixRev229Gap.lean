import PrefixRev229Envelope
open Cubic ColumnAudit Filter Real Topology
noncomputable section
namespace Rev229

theorem anyLower (law : ResponseLaw) {ι : Type} {l : Filter ι} [l.NeBot]
    {s : ι → ℝ} {q : ℝ} (t : Tendsto s l (𝓝[>] 0))
    (m : Tendsto (powerIndex (rightMag onset) ∘ s) l (𝓝 q)) : 1/7 ≤ q := by
  obtain ⟨C,c,p⟩ := law
  have u := ((Real.tendsto_log_nhdsGT_zero.const_div_atBot (log C)).comp t).add_const 1
  rw [zero_add] at u
  suffices (1:ℝ) ≤ 7*q by linarith
  apply le_of_tendsto_of_tendsto u (m.const_mul 7)
  filter_upwards [t.eventually (Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))] with i hi
  have y := log_le_log (pow_pos (rightMag_pos onset_pos.le hi.1) 7) (p _ hi.1 hi.2.le).1
  have a := log_neg hi.1 hi.2
  rw [log_mul c.ne' hi.1.ne', log_pow] at y
  push_cast at y
  have z := div_le_div_of_nonpos_of_le a.le y
  rw [add_div,div_self a.ne,mul_div_assoc] at z
  exact z

def JointLaw : Prop :=
  ∀ (s : ℕ → ℝ) (q b : ℝ), Tendsto s atTop (𝓝[>] 0) →
    Tendsto (powerIndex (rightMag onset) ∘ s) atTop (𝓝 q) →
    Tendsto (powerIndex (energyGain onset) ∘ s) atTop (𝓝 b) →
    1/7 ≤ q ∧ q ≤ 1/3 ∧ 2*q ≤ b ∧ b ≤ 1-q ∧ 2/7 ≤ 1+q-b

theorem takeJoint : Supply → JointLaw := by
  intro src s q b t m e
  have a := anyLower (takeSeventh src) t m
  obtain ⟨x,y,z⟩ := criticalJoint t m e
  exact ⟨a,z,x,y,by linarith only [a,y]⟩

def ColumnLaw : Prop :=
  ∀ a b : ℝ, agreeAt (deltaSamples onset) a → Tendsto (outer onset) atTop (𝓝 b) →
    1/7 ≤ a ∧ a ≤ 1/3 ∧ 2*a ≤ b ∧ b ≤ 1-a ∧ 2/7 ≤ 1+a-b

theorem takeColumn : Supply → ColumnLaw := by
  intro src a b m e
  have d := (delta_criterion onset_pos.le).mpr m
  have h := anyLower (takeSeventh src) tendsto_id d.2
  obtain ⟨x,y,z,_⟩ := criticalSamples m e
  exact ⟨h,z,x,y,by linarith only [h,y]⟩

def IndexLaw : Prop :=
  ∀ u b : ℝ, HasPower (gain onset) u → HasPower (energyGain onset) b →
    8/7 ≤ u ∧ u ≤ 4/3 ∧ 2*u-2 ≤ b ∧ b ≤ 2-u ∧ 2/7 ≤ u-b

theorem takeIndex : Supply → IndexLaw := by
  intro src u b h e
  have s : HasPower (rightMag onset) (u-1) := by
    apply (pressure_power_iff onset_pos.le).mp
    rw [show 1+(u-1) = u by ring]
    exact h
  have l := anyLower (takeSeventh src) tendsto_id s.2
  obtain ⟨y,z,w⟩ := criticalReal h e
  exact ⟨by linarith,w,y,z,by linarith only [l,z]⟩

#print axioms anyLower
#print axioms takeJoint
#print axioms takeColumn
#print axioms takeIndex

end Rev229
