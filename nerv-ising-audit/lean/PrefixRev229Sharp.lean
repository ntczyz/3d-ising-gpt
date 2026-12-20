import PrefixRev229FastRead
import PrefixRev229PowerInterval

open Cubic Cubic.Spatial ColumnAudit Real Filter Topology
noncomputable section
namespace Rev229

def IsothermLaw : Prop :=
  ∃ (S : Moments) (P q δ : ℝ),
    FreeLimits S ∧ (∀ r : ℕ, 0 < axial S r) ∧
    0 < P ∧ P < 1/2 ∧ 0 < 2*log 8 + log P ∧
    Tendsto (fun r => axial S (2*r) / axial S r) atTop (𝓝 P) ∧
    q = -log P / (2*log 8 + log P) ∧ 1/5 < q ∧ q ≤ 1/3 ∧
    3 ≤ δ ∧ δ < 5 ∧ δ⁻¹ = q ∧
    HasPower (rightMag onset) q ∧
    HasPower (gain onset) (1+q) ∧
    agreeAt (deltaSamples onset) q ∧
    ∀ (s : ℕ → ℝ) (b : ℝ), Tendsto s atTop (𝓝[>] 0) →
      Tendsto (powerIndex (energyGain onset) ∘ s) atTop (𝓝 b) →
      2*q ≤ b ∧ b ≤ 1-q ∧ 2/5 < 1+q-b

theorem takeIsotherm : SharpSupply → IsothermLaw := by
  intro w
  obtain ⟨T,P,hf,hp,pos,lim,d,x,y,v⟩ := takeGrid (sharpToGrid w)
  obtain ⟨S,m,C,g,f⟩ := readSharp w
  have eq := Cubic.Spatial.unique hf g.limits
  subst T
  have l := strictLogRatio g f hp lim
  have r := indexFloor l d
  have a := slopeCap x
  obtain ⟨z,j,i⟩ := invertInterval r a
  have k : P < 1/2 := by
    apply (log_lt_log_iff hp (by norm_num : (0:ℝ) < 1/2)).mp
    simpa only [one_div,log_inv] using l
  refine ⟨S,P,axisIndex P,1/(axisIndex P),g.limits,pos,hp,k,d,lim,rfl,r,a,z,j,i,x,y,v,?_⟩
  intro s b st b0
  obtain ⟨b1,b2,_⟩ := criticalJoint st (x.2.comp st) b0
  exact ⟨b1,b2,by linarith only [r,b2]⟩

theorem takeRawGrid : SharpSupply → GridLaw := fun s => takeGrid (sharpToGrid s)

#print axioms takeIsotherm
#print axioms takeRawGrid

end Rev229
