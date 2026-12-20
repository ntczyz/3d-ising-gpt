import PrefixRev229Sharp

open Cubic Cubic.Spatial ColumnAudit Real Filter Topology
noncomputable section
namespace Rev229

def finiteReading (K : ℝ) (j : ℕ) :=
  let h := mesh (j+1)
  let L : ℕ := ⌈6 / (h^2/4)⌉₊ + 1
  (-log ((fieldApprox K h L - fieldApprox K 0 L) / h)) / ((j:ℝ)+1)

theorem readoutEquals (K : ℝ) (j : ℕ) : finiteReading K j = deltaSamples K j := by
  unfold finiteReading deltaSamples logSamples powerIndex probe evalP resolution mesh
  simp only [log_exp,Nat.cast_succ,div_neg,neg_div]

def ProbeLaw : Prop :=
  ∃ q : ℝ, 1/5 < q ∧ q ≤ 1/3 ∧
    Tendsto (finiteReading onset) atTop (𝓝 q) ∧ HasPower (rightMag onset) q ∧
    HasPower (gain onset) (1+q)

theorem takeProbe : SharpSupply → ProbeLaw := by
  intro s
  obtain ⟨_,_,q,_,_,_,_,_,_,_,_,l,r,_,_,_,m,p,d,_⟩ := takeIsotherm s
  refine ⟨q,l,r,?_,m,p⟩
  have eq : finiteReading onset = deltaSamples onset := funext (readoutEquals onset)
  rw [eq]
  exact agreeAt_iff.mp d

def ResidualLaw : Prop :=
  ∃ q : ℝ, 1/5 < q ∧ q ≤ 1/3 ∧ HasPower (rightMag onset) q ∧
    HasPower (gain onset) (1+q) ∧
    ∀ b : ℝ, HasPower (energyGain onset) b →
      2*q ≤ b ∧ b ≤ 1-q ∧ 2/5 < 1+q-b ∧
      Tendsto (fun t => log t / log (balanced t)) (𝓝[>] 0) (𝓝 (1+q-b)) ∧
      (∀ ξ m χ : ℝ → ℝ,
        Matches (gain onset) balanced ξ (-1/3) 0 →
        Matches (gain onset) balanced m 1 (-1) →
        Matches (gain onset) balanced χ 1 (-2) →
        HasPower ξ (-((1+q)/(3*(1+q-b)))) ∧
        HasPower m (q/(1+q-b)) ∧ HasPower χ (-((1-q)/(1+q-b)))) ∧
      ∀ C : ℝ → ℝ, Matches (gain onset) balanced (fun t => t^2 * C t) 1 0 →
        HasPower C (-(2 - (1+q)/(1+q-b)))

theorem takeResidual : SharpSupply → Supply → ResidualLaw := by
  intro raw h
  obtain ⟨q,l,r,_,m,p⟩ := takeProbe raw
  refine ⟨q,l,r,m,p,?_⟩
  intro b hb
  obtain ⟨x,y,_⟩ := criticalReal p hb
  obtain ⟨_,j,a,t⟩ := takeTranslation h _ _ p hb
  refine ⟨by linarith only [x],by linarith only [y],by linarith only [l,y],j,?_,t⟩
  rw [show 1+q-1=q by ring,show 2-(1+q)=1-q by ring] at a
  exact a

#print axioms readoutEquals
#print axioms takeProbe
#print axioms takeResidual

end Rev229
