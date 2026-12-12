import Isotropic148

/-! The final polynomial has only real constants, the independent variable
    X, and the distinct Euler derivatives as generators. -/
namespace NoEquation148
open BoundaryJet148 MovingPole148 InverseLimit148 PowerSeries
open Filter
open scoped Topology
noncomputable section
variable {I : Type*}

def ordinary : Expr Series I → Prop
  | .con a => a = X ∨ ∃ z, a = C ℝ z
  | .var _ => True
  | .add p q => ordinary p ∧ ordinary q
  | .mul p q => ordinary p ∧ ordinary q

open Classical in
def read (a : Series) (k : ℕ) : ℝ :=
  if a = X then x k else constantCoeff ℝ a

theorem read_var (k : ℕ) : read X k = x k := by simp [read]
theorem read_real (z : ℝ) (k : ℕ) : read (C ℝ z) k = z := by
  have h : C ℝ z ≠ X := by
    intro eq
    have bad := congrArg (coeff ℝ 1) eq
    simp at bad
  simp [read,h]

theorem jet_var : Jet (read X) X := by
  refine ⟨fun n k => if n=0 then x k else if n=1 then 1 else 0,
     by funext k; simp [read_var],?_,?_⟩
  · intro n
    refine ⟨1,fun k => ?_⟩
    have hx : |x k| ≤ 1 := by
      have hp : 0 < (k:ℝ)+1 := by positivity
      rw [x,abs_div,abs_of_pos hp,div_le_iff hp]
      simp
    dsimp only
    split
    · exact hx
    · split <;> norm_num
  · intro n k
    cases n with
    | zero => simp
    | succ n =>
      cases n with
      | zero => simp
      | succ n => simp [coeff_X]

theorem jet_real (z : ℝ) : Jet (read (C ℝ z)) (C ℝ z) := by
  refine ⟨fun n _ => if n=0 then z else 0, by funext k; simp [read_real],?_,?_⟩
  · intro n
    refine ⟨|z|,fun k => ?_⟩
    dsimp only
    split <;> simp
  · intro n k
    cases n <;> simp

theorem standard (p : Expr Series I) (h : ordinary p) :
    Growth148.bounded p ∧ coeffOK read p := by
  induction p with
  | con a =>
    rcases h with rfl | ⟨z,rfl⟩
    · refine ⟨⟨1,one_pos,?_⟩,jet_var⟩
      intro k
      rw [coeff_X]
      split <;> norm_num
    · refine ⟨⟨|z|+1,by positivity,?_⟩,jet_real z⟩
      intro k
      cases k <;> simp
      positivity
  | var i => exact ⟨True.intro,True.intro⟩
  | add p q l r => exact ⟨⟨(l h.1).1,(r h.2).1⟩,⟨(l h.1).2,(r h.2).2⟩⟩
  | mul p q l r => exact ⟨⟨(l h.1).1,(r h.2).1⟩,⟨(l h.1).2,(r h.2).2⟩⟩

-- No separate positive mass hypothesis. The witness at m=3 rules out
-- the zero measure via positivity of b_6 and log convexity.
theorem positive_mass (b : ℕ → ℝ) (hn : 0≤b 0) (hc : ∀ r, b (r+1)^2 ≤ b r * b (r+2))
    (hs : 0 < b 6) : 0 < b 0 := by
  by_contra h
  have z (n : ℕ) : b n = 0 := by
    induction n with
    | zero => linarith
    | succ n ih =>
      have g := hc n
      rw [ih,zero_mul] at g
      nlinarith
  exact hs.ne' (z 6)

theorem separation [Fintype I] [DecidableEq I]
    (t P R : ℝ) (ht : 0<t) (lt : t<1) (hP : 0<P) (hR : 0<R)
    (μ : ℕ → Spectrum) (limits : ordinary_limits μ)
    (up : ∀ m : ℕ, ∃ C : ℝ, ∃ N : ℕ, ∀ l ≥ N, invMoment (μ l) (2*m) ≤ C)
    (low : ∀ m ≥ 3, ∀ᶠ l in atTop,
      Nonempty (Witness148.Board t P R (invMoment (μ l) (2*m)) m))
    (r : I → ℕ) (distinct : Function.Injective r) (g : I → DataSeq)
    (samples : ∀ i k, Tendsto (fun l => Isotropic148.obs (μ l) (r i) 0 k) atTop (𝓝 (g i k))) :
    ∃ norm : ℝ, 0 < norm ∧
      Tendsto (fun l => invMoment (μ l) 1) atTop (𝓝 norm) ∧
      ∀ p : Expr Series I, ordinary p → (∃ w : I → Series, ev w p ≠ 0) →
        ∃ k, value read (fun i k => g i k / norm) p k ≠ 0 := by
  obtain ⟨b,hb,hn,_,mono,hc⟩ := limit_properties μ limits (even_bounds μ up)
  have hs : 0 < b 6 := by
    have z : P^(2*(3+1)^2) * Witness148.witness t R 3 ^ 2 ≤ b 6 := by
      apply ge_of_tendsto (hb (2*3))
      filter_upwards [low 3 le_rfl] with l h
      exact h.elim (fun w => Witness148.sum_lower _ _ _ _ _ w ht lt hP hR)
    have a := (Witness148.factors t ht lt).1
    have d := (Witness148.factors t ht lt).2.2.2.1
    exact lt_of_lt_of_le (by unfold Witness148.witness; positivity) z
  have h0 := positive_mass b hn hc hs
  have mass : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ l in atTop, δ ≤ invMoment (μ l) 0 :=
    ⟨b 0/2, by positivity, ((hb 0).eventually (lt_mem_nhds (half_lt_self h0))).mono
      (fun _ h => le_of_lt h)⟩
  refine ⟨b 1,h0.trans_le (mono (by omega)),hb 1,?_⟩
  intro p h w
  obtain ⟨hd,hj⟩ := standard p h
  exact not_forall.mp (Isotropic148.no_relation t P R ht lt hP hR μ limits mass
      up low r distinct g samples _ (hb 1) p hd w read hj)

#print axioms standard
#print axioms positive_mass
#print axioms separation
end
end NoEquation148
