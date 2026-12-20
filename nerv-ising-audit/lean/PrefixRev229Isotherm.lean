import PrefixRev229Fill
import PrefixRev229Negative

open Cubic Cubic.Spatial ColumnAudit Filter Topology Real
noncomputable section
namespace Rev229

def axisIndex (P : ℝ) := -Real.log P / (2*Real.log 8 + Real.log P)

theorem computedIndex (P : ℝ) : rise P / descent P = axisIndex P := by
  have a : log 8 = 3*log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num,log_pow]
    norm_num
  unfold axisIndex descent rise
  rw [a]
  have b : -(3*log 2 + log P / 2) = ((-1:ℝ)/2) * (2*(3*log 2)+log P) := by ring
  rw [b,show log P / 2 = ((-1:ℝ)/2)*(-log P) by ring]
  exact mul_div_mul_left _ _ (by norm_num : (-1:ℝ)/2 ≠ 0)

theorem continuumIndex {S : Moments} {m : ℕ → ℝ} {C P : ℝ}
    (g : FieldGeometry S m C) (pos : 0 < P)
    (p : Tendsto (fun r => axial S (2*r) / axial S r) atTop (𝓝 P)) :
    HasPower (rightMag onset) (axisIndex P) := by
  have v := sampleRise g pos p
  have r := sampleDescent g v
  rw [←computedIndex]
  exact liftRates onset_pos.le (fieldsPos g) (fieldsLimit g)
    (strictlyDown g r) r (sampleMoment g v)

def GridLaw : Prop :=
  ∃ (S : Moments) (P : ℝ), FreeLimits S ∧ 0 < P ∧
    (∀ r : ℕ, 0 < axial S r) ∧
    Tendsto (fun r => axial S (2*r) / axial S r) atTop (𝓝 P) ∧
    0 < 2*Real.log 8 + Real.log P ∧
    HasPower (rightMag onset) (axisIndex P) ∧
    HasPower (gain onset) (1+axisIndex P) ∧
    agreeAt (deltaSamples onset) (axisIndex P)

theorem takeGrid : GridSupply → GridLaw := by
  intro w
  obtain ⟨S,m,C,g⟩ := readGrid w
  obtain ⟨P,pos,p⟩ := g.rate
  have t := continuumIndex g pos p
  have v := strictlyDown g (sampleDescent g (sampleRise g pos p))
  refine ⟨S,P,g.limits,pos,?_,p,?_,t,(pressure_power_iff onset_pos.le).mpr t,
    (delta_criterion onset_pos.le).mp t⟩
  · intro r
    rw [←g.m_square]
    exact sq_pos_of_pos (g.m_pos _)
  · have f : log 8 = 3*log 2 := by
      rw [show (8:ℝ) = 2^3 by norm_num,log_pow]
      norm_num
    unfold descent rise at v
    linarith only [v,f]

#print axioms computedIndex
#print axioms continuumIndex
#print axioms takeGrid

end Rev229
