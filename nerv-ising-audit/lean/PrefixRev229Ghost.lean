import PrefixRev229EdgeExpect
import Lower.Gibbs

open Cubic Cubic.Switch Finset
open private graph Edge Vertex ghost_corr field_response from Switch.Torus
noncomputable section
namespace Rev229
variable {N : ℕ} [NeZero N] {K h : ℝ}

def fieldTerm (N : ℕ) [NeZero N] (hK : 0 < K) (hh : 0 < h) (v : Site N) : ℝ :=
  (graph N hK hh).cov (some 0) none (some v) none

theorem termPos (hK : 0 < K) (hh : 0 < h) (v : Site N) : 0 ≤ fieldTerm N hK hh v := by
  let G := graph N hK hh
  let P : Lower.Ends (Vertex N) (Edge N) := ⟨G.l,G.r⟩
  exact P.cov_nn G.nonneg (some 0) none (some v) none

omit [NeZero N] in
theorem pairGhost (v : Site N) (σ : Spin (Vertex N)) :
    pair (some 0) none σ * pair (some v) none σ = pair (some 0) (some v) σ := by
  unfold pair
  have hv : sign (σ none) * sign (σ none) = 1 := by
    cases σ none <;> norm_num [sign]
  rw [mul_mul_mul_comm,hv,mul_one]

theorem termValue (hK : 0 < K) (hh : 0 < h) (v : Site N) :
    fieldTerm N hK hh v =
      (graph N hK hh).corr univ (some 0) (some v) - (torusMag N K h)^2 := by
  have f : (fun σ : Spin (Vertex N) => pair (some 0) none σ * pair (some v) none σ) =
      pair (some 0) (some v) := funext (pairGhost v)
  rw [fieldTerm,Net.cov,f,ghost_corr,ghost_corr,sq]
  rfl

theorem lowerTerm {r : ℕ} (hK : 0 < K) (hh : 0 < h) (hN : 2*r+1 < N)
    (x : Plus.Site) (hx : x ∈ Plus.box r) :
    openPair K r x - (torusMag N K h)^2 ≤ fieldTerm N hK hh (Plus.pos 0 x) := by
  rw [termValue]
  exact sub_le_sub (liftPair hK hh hN x hx) le_rfl

theorem magDerivative (N : ℕ) [NeZero N] (hK : 0 < K) (hh : 0 < h) :
    deriv (torusMag N K) h = ∑ v, fieldTerm N hK hh v :=
  field_response N hK hh

#print axioms termPos
#print axioms pairGhost
#print axioms termValue
#print axioms lowerTerm
#print axioms magDerivative

end Rev229
