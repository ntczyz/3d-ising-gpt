import PrefixRev229Link
import PrefixRev229Swap

open Cubic Cubic.Switch Finset
open private graph Vertex Edge from Switch.Torus
noncomputable section
namespace Rev229

variable {N r : ℕ} [NeZero N] {K h : ℝ}

def openPair (K : ℝ) (r : ℕ) (x : Plus.Site) :=
  Plus.boxExpectation r K .free
    (fun τ => Plus.localSpin .free τ 0 * Plus.localSpin .free τ x)

theorem embeddedPair (x : Plus.Site) (hx : x ∈ Plus.box r) (σ : Spin (Vertex N)) :
    pair (some 0) (some (Plus.pos 0 x)) σ =
      Plus.localSpin .free (restrictBox r σ) 0 * Plus.localSpin .free (restrictBox r σ) x := by
  rw [localEmbedded σ _ (Plus.zero_in r), localEmbedded σ _ hx, neg_mul_neg,Plus.pos_zero]
  rfl

theorem inBoxCorr (hK : 0 < K) (hh : 0 < h) (hN : 2*r+1 < N)
    (x : Plus.Site) (hx : x ∈ Plus.box r) :
    (graph N hK hh).corr (innerLinks N r) (some 0) (some (Plus.pos 0 x)) = openPair K r x := by
  let g := fun τ : Plus.BoxConfig r => Plus.weight K .free τ
  let f := fun τ : Plus.BoxConfig r =>
    Plus.localSpin .free τ 0 * Plus.localSpin .free τ x * g τ
  have l : 0 < ∑ τ, g τ := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have w : 0 < (graph N hK hh).Z (innerLinks N r) unit :=
    sum_pos (fun _ _ => mul_pos (Real.exp_pos _) zero_lt_one) univ_nonempty
  unfold Net.corr openPair Plus.boxExpectation
  rw [div_eq_div_iff w.ne' l.ne']
  have e := cancelFibre (vertexAt N) (vertexUnique hN) f g
  simp only [Net.Z,insideWeight hK hh hN,embeddedPair x hx,unit,mul_one]
  refine Eq.trans ?_ e
  exact congrArg (fun z => z * ∑ τ, g τ)
    (sum_congr rfl fun σ _ => mul_comm _ _)

theorem liftPair (hK : 0 < K) (hh : 0 < h) (hN : 2*r+1 < N)
    (x : Plus.Site) (hx : x ∈ Plus.box r) :
    openPair K r x ≤ (graph N hK hh).corr univ (some 0) (some (Plus.pos 0 x)) := by
  rw [←inBoxCorr hK hh hN x hx]
  exact (graph N hK hh).corr_mono (subset_univ _) _ _

#print axioms embeddedPair
#print axioms inBoxCorr
#print axioms liftPair

end Rev229
