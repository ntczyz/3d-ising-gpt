import Stride174Spectrum
import Stride174Weak
namespace Stride174
open InverseLimit148 Isotropic148 BoundaryJet148 NoEquation148 MovingPole148
open Filter
open scoped BigOperators Topology
noncomputable section

/-- Simultaneous separation, with a single normalization and no assumed
convergence of the negative-axis samples, for every modulus and jet order. -/
theorem joint_samples (w r : ℕ)
    (t P R : ℝ) (ht : 0<t) (lt : t<1) (hP : 0<P) (hR : 0<R)
    (μ : ℕ → Spectrum) (limits : ordinary_limits μ)
    (up : ∀ m : ℕ, ∃ C : ℝ, ∃ N : ℕ, ∀ l ≥ N, invMoment (μ l) (2*m) ≤ C)
    (low : ∀ m ≥ 3, ∀ᶠ l in atTop,
      Nonempty (Witness148.Board t P R (invMoment (μ l) (2*m)) m)) :
    ∃ (norm : ℝ) (g : Idx w r → DataSeq), 0 < norm ∧
      Tendsto (fun l => invMoment (μ l) 1) atTop (𝓝 norm) ∧
      (∀ ij k, Tendsto (fun l => obs (thin (μ l) ij.1) ij.2.val 0 k)
        atTop (𝓝 (g ij k))) ∧
      ∀ p : Expr Series (Idx w r), ordinary p → (∃ v : Idx w r → Series, ev v p ≠ 0) →
        ∃ k, value read (fun ij k => g ij k / norm) p k ≠ 0 := by
  obtain ⟨b,hb,hn,_,mono,hc⟩ := limit_properties μ limits (even_bounds μ up)
  have hs : 0 < b 6 := by
    have z : P^(2*(3+1)^2) * Witness148.witness t R 3 ^ 2 ≤ b 6 := by
      apply ge_of_tendsto (hb (2*3))
      filter_upwards [low 3 le_rfl] with l h
      exact h.elim (fun e => Witness148.sum_lower _ _ _ _ _ e ht lt hP hR)
    have a := (Witness148.factors t ht lt).1
    have d := (Witness148.factors t ht lt).2.2.2.1
    exact lt_of_lt_of_le (by unfold Witness148.witness; positivity) z
  have pos (n : ℕ) : 0 < b n := (positive_mass b hn hc hs).trans_le (mono (Nat.zero_le n))
  have ex : Witness148.Exhaustion t P R b :=
    fun m hm => ⟨fun l => invMoment (μ l) (2*m),hb _,low m hm⟩
  have sp := Real.log_pos (Diagonal148.persistent t ht lt)
  obtain ⟨N,fast⟩ := ThermoTail148.tilted_lower b pos mono _ _ sp
    (Witness148.lower_limit t P R b ht lt hP hR ex)
  choose g hg using fun (ij : Idx w r) k => Stride174Weak.obs_converges _
    (limits_thin μ limits ij.1) ij.2.val k
  refine ⟨b 1,g,pos 1,hb 1,hg,?_⟩
  intro p hyp nonzero
  obtain ⟨bounded,ok⟩ := standard p hyp
  apply not_forall.mp
  intro allzero
  apply joint_free (ThermoTail148.tilted_moment b pos mono hc)
    w r (div_pos sp (by norm_num : (0:ℝ)<3)) N fast p bounded nonzero
  exact formal_relation read _ _
    (fun ij => stride_jet μ limits b hb (pos 1) ij (g ij) (hg ij)) p ok allzero

#print axioms joint_samples
end
end Stride174
