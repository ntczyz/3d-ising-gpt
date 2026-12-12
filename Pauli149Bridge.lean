import Pauli149Moment
open scoped BigOperators Matrix
namespace Pauli149
open Finset Tile148 Diagonal148 Filter
noncomputable section

-- A concrete inverse-moment realization, requiring one combinatorial route.
-- There is no assumption on the coefficients or signs of the other terms,
-- on the checkerboard probability, or on endpoint eigenvector ratios.
structure Sample (t : ℝ) (m : ℕ) where
  I : Type
  [finite : Fintype I]
  [dec : DecidableEq I]
  E : Finset (I × I)
  deg : boundedCut E
  S : Finset I
  C : ℕ → Finset I
  inc : Monotone C
  grow : grows E C
  seed : S ⊆ C 0
  size : (C m).card ≤ 2*(m+1)^2
  z : Config I
  bip : board E z (C m)
  sign : chi S z = -1
  X : Config I
  last : (mark X).card ≤ 2*m
  spine : Route E m S blank (Witness148.resting m) (2*m^2) (2*m^2+2*m) X
  η : Config I → ℝ
  α : ℝ
  μ : ℝ
  main : eigen t E η α
  epos : ∀ x, 0<η x
  apos : 0<α
  mpos : 0≤μ
  total : (∑ x, law t E η x)=1

attribute [instance] Sample.finite Sample.dec

def Sample.value {t : ℝ} {m : ℕ} (B : Sample t m) :=
    moment t B.E B.η B.α B.μ m B.S

theorem transfer_lower (t : ℝ) (ht : 0<t) (lt : t<1) (m : ℕ) (D : Sample t m) :
    cost t ^ (2*(m+1)^2) * (Witness148.witness t (ratio t) m)^2 ≤ D.value := by
  rw [Sample.value, moment_eq t ht lt D.E D.η D.α D.μ D.epos D.main]
  apply law_lower t ht lt D.E D.η D.α D.apos D.epos D.main D.deg D.total _ (D.C m) D.size D.z
  intro x matchz
  apply pointwise t ht lt D.E D.η D.α D.μ D.apos D.mpos D.epos D.main m D.S D.X x D.spine D.last
  · apply localized D.E x D.C D.inc D.grow 0 m D.S blank D.seed
    · simp [blank]
    · rw [zero_add]
      exact force_color _ _ _ _ D.bip matchz
  · rw [seed_color D.S (D.C m) x D.z
        (D.seed.trans (D.inc (Nat.zero_le m))) matchz,D.sign]

def Limit (t : ℝ) (b : ℕ → ℝ) : Prop :=
  ∀ m ≥ 3, ∃ D : ℕ → Sample t m, Tendsto (fun k => (D k).value) atTop (nhds (b (2*m)))

theorem cubic (t : ℝ) (ht : 0<t) (lt : t<1) (b : ℕ → ℝ) (lim : Limit t b) :
    ∀ m ≥ 3, 2*Real.log (Witness148.stay t)*ThermoTail148.inner (m-3) -
      Witness148.cost t (cost t) (ratio t)*(m:ℝ)^2 ≤ Real.log (b (2*m)) := by
  intro m hm
  obtain ⟨D,hD⟩ := lim m hm
  apply Witness148.cubic _ _ _ _ m hm ht lt (cost_range _ ht lt).1 (ratio_pos _ ht lt).1
  exact ge_of_tendsto hD (eventually_of_forall (fun k => transfer_lower t ht lt m (D k)))

theorem excludes {J : Type*} [Fintype J] [DecidableEq J]
    (t : ℝ) (ht : 0<t) (lt : t<1) (b : ℕ → ℝ) (lim : Limit t b)
    (hp : ∀ n, 0 < b n) (hm : Monotone b)
    (hc : ∀ n, b (n+1)^2 ≤ b n * b (n+2))
    (r : J → ℕ) (distinct : Function.Injective r) (p : Growth148.Relation J)
    (hb : Growth148.bounded p)
    (nz : ∃ i, MovingPole148.grad (Growth148.jets (ThermoTail148.normalized b) r) p i ≠ 0) :
    MovingPole148.ev (Growth148.jets (ThermoTail148.normalized b) r) p ≠ 0 := by
  exact ThermoTail148.excludes b hp hm hc (Real.log (Witness148.stay t))
    (Witness148.cost t (cost t) (ratio t)) (Real.log_pos (persistent t ht lt))
    (cubic t ht lt b lim) r distinct p hb nz

#print axioms transfer_lower
#print axioms cubic
#print axioms excludes
end
end Pauli149
