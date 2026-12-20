import PrefixRev229Receive
import PrefixRev229Optimize
import PrefixRev229Onset
open Cubic Cubic.Plus ColumnAudit Filter Real Topology
noncomputable section
namespace Rev229

def Supply : Prop := (∃ F : IsingPort.Line, F.Laws ∧
    ∃ C H : F.R, ∀ r : Nat, F.le F.o (F.natural (r+1)) → ∃ m j : F.R,
      F.le (F.average r F.critical true (fun σ => F.spin true σ IsingPort.origin)) (F.mul C m) ∧
      F.le (F.natural (r+1)) j ∧ F.le (F.mul j (F.mul m m)) H)

def CenterLaw : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ r : ℕ, ((r:ℝ)+1) * central onset 0 r ^ 2 ≤ D

def ResponseLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
    rightMag onset h ^ 7 ≤ C*h ∧
    h^6 ≤ C * energyGain onset h ^ 7 ∧
    gain onset h ^ 7 ≤ C*h^8

theorem takeBox : Supply → CenterLaw := by
  rintro ⟨_,hl,s⟩
  exact centerReading hl s

theorem takeSeventh : Supply → ResponseLaw := by
  intro source
  obtain ⟨D,d,me⟩ := takeBox source
  let E := (2*(D+109))^7
  let T := multiplier onset
  have y := multiplierPos onset_pos
  have w : 0 < E := by unfold E; positivity
  have r : 0 < T := y
  refine ⟨E+T^7*E, by positivity, ?_⟩
  intro h hh hs
  have a := magnetSeventh d me hh hs
  have v := (actualEstimates le_rfl h hh hs).1
  have k := pow_le_pow_left₀ hh.le (removeGain onset_pos hh hs v) 7
  rw [mul_pow,mul_pow] at k
  have ep := ColumnEnergy.gain_pos onset_pos hh
  have g := ABF.gain_mag onset_pos.le hh
  have n := sub_pos.mpr (pressure_gain onset_pos.le hh)
  have e : E ≤ E+T^7*E := le_add_of_nonneg_right (by positivity)
  have b := a.trans (mul_le_mul_of_nonneg_right e hh.le)
  refine ⟨b,?_,?_⟩
  · have t := mul_le_mul_of_nonneg_left a
      (show 0 ≤ T^7 * energyGain onset h ^ 7 by positivity)
    have x : T^7*E ≤ E+T^7*E := le_add_of_nonneg_left w.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right x (pow_nonneg ep.le 7))
    apply le_of_mul_le_mul_right _ hh
    change h^7 ≤ T^7 * energyGain onset h ^ 7 * rightMag onset h ^ 7 at k
    exact (k.trans t).trans_eq (by unfold E; ring)
  · have u := pow_le_pow_left₀ n.le g 7
    rw [mul_pow] at u
    exact (u.trans (mul_le_mul_of_nonneg_left b (pow_nonneg hh.le 7))).trans_eq (by ring)

#print axioms takeBox
#print axioms takeSeventh

end Rev229
