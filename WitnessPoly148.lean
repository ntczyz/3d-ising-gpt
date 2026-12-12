import SampleWeak148
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Upgrade SampleWeak148.separation_auto_samples from abstract Expr witnesses
    to any nonzero real multivariate polynomial P ∈ ℝ[x, Y_i]. -/
namespace WitnessPoly148
open InverseLimit148 BoundaryJet148 MovingPole148 NoEquation148 SampleWeak148
open Filter Finset
open scoped BigOperators Topology
noncomputable section

/-- Embed a real univariate polynomial into formal real power series. -/
def polyToSeries (q : Polynomial ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => q.coeff n

theorem polyToSeries_C (r : ℝ) :
    polyToSeries (Polynomial.C r) = PowerSeries.C ℝ r := by
  ext n
  rw [polyToSeries, PowerSeries.coeff_mk, Polynomial.coeff_C, PowerSeries.coeff_C]

theorem polyToSeries_X :
    polyToSeries Polynomial.X = PowerSeries.X := by
  ext n
  rw [polyToSeries, PowerSeries.coeff_mk, Polynomial.coeff_X, PowerSeries.coeff_X]
  by_cases h : n = 1 <;> simp [h, eq_comm]

theorem polyToSeries_add (p q : Polynomial ℝ) :
    polyToSeries (p + q) = polyToSeries p + polyToSeries q := by
  ext n
  simp [polyToSeries]

theorem polyToSeries_mul (p q : Polynomial ℝ) :
    polyToSeries (p * q) = polyToSeries p * polyToSeries q := by
  ext n
  rw [polyToSeries, PowerSeries.coeff_mk, Polynomial.coeff_mul, PowerSeries.coeff_mul]
  apply sum_congr rfl
  rintro ⟨i, j⟩ _
  simp [polyToSeries]

theorem polyToSeries_ne_zero {q : Polynomial ℝ} (hq : q ≠ 0) :
    polyToSeries q ≠ 0 := by
  intro h
  apply hq
  ext n
  have := congrArg (PowerSeries.coeff ℝ n) h
  simpa [polyToSeries] using this

/-- Any multivariate real polynomial can be represented as an ordinary Expr
    with exact agreement on both negative-axis samples and constant evaluations. -/
theorem exists_expr {I : Type*} (P : MvPolynomial (Option I) ℝ) :
    ∃ p : Expr Series I, ordinary p ∧
      (∀ g k, value read g p k =
        MvPolynomial.eval (Option.elim' (x k) (fun i => g i k)) P) ∧
      (∀ c : I → ℝ, ev (fun i => PowerSeries.C ℝ (c i)) p =
        polyToSeries (MvPolynomial.eval₂ Polynomial.C
          (Option.elim' Polynomial.X (fun i => Polynomial.C (c i))) P)) := by
  induction P using MvPolynomial.induction_on with
  | h_C r =>
    refine ⟨.con (PowerSeries.C ℝ r), Or.inr ⟨r, rfl⟩, ?_, ?_⟩
    · intro g k
      simp [value, read_real]
    · intro c
      simp [ev, polyToSeries_C]
  | h_add P Q hp hq =>
    obtain ⟨p, hop, hvp, hep⟩ := hp
    obtain ⟨q, hoq, hvq, heq⟩ := hq
    refine ⟨.add p q, ⟨hop, hoq⟩, ?_, ?_⟩
    · intro g k
      simp [value, hvp, hvq]
    · intro c
      simp [ev, hep, heq, polyToSeries_add]
  | h_X P v hp =>
    obtain ⟨p, hop, hvp, hep⟩ := hp
    cases v with
    | none =>
      refine ⟨.mul p (.con PowerSeries.X), ⟨hop, Or.inl rfl⟩, ?_, ?_⟩
      · intro g k
        simp [value, read_var, hvp]
      · intro c
        simp [ev, hep, polyToSeries_mul, polyToSeries_X]
    | some i =>
      refine ⟨.mul p (.var i), ⟨hop, True.intro⟩, ?_, ?_⟩
      · intro g k
        simp [value, hvp]
      · intro c
        simp [ev, hep, polyToSeries_mul, polyToSeries_C]

/-- A nonzero univariate real polynomial has a real non-root (via Growth148.polynomial_lower). -/
theorem exists_real_ne_zero_poly (q : Polynomial ℝ) (hq : q ≠ 0) :
    ∃ r : ℝ, q.eval r ≠ 0 := by
  have hlc : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
  obtain ⟨δ, hδ, L, hL⟩ := Growth148.polynomial_lower
    (fun i : Fin (q.natDegree + 1) => i.val) Fin.val_injective
    (fun i => q.coeff i.val) ⟨⟨q.natDegree, Nat.lt_succ_self _⟩, hlc⟩
  refine ⟨(L : ℝ), ?_⟩
  have hev : q.eval (L : ℝ) = ∑ i : Fin (q.natDegree + 1), q.coeff i.val * (L : ℝ) ^ i.val := by
    rw [Polynomial.eval_eq_sum_range, Fin.sum_univ_eq_sum_range (fun n => q.coeff n * (L : ℝ) ^ n)]
  rw [hev]
  intro h0
  have h1 := hL L le_rfl
  rw [h0, abs_zero] at h1
  linarith

/-- Every nonzero multivariate real polynomial in Fin n variables is nonzero
    at some real tuple. -/
theorem exists_real_eval_ne_zero_fin :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℝ),
      P ≠ 0 → ∃ v : Fin n → ℝ, MvPolynomial.eval v P ≠ 0
  | 0, P, hP => by
    refine ⟨Fin.elim0, ?_⟩
    intro h
    apply hP
    have hconst : P = MvPolynomial.C (MvPolynomial.coeff 0 P) := by
      ext m
      have hm : m = 0 := Subsingleton.elim m 0
      subst hm
      simp [MvPolynomial.coeff_C]
    rw [hconst] at h ⊢
    simp only [MvPolynomial.eval_C] at h
    rw [h, map_zero]
  | n + 1, P, hP => by
    let Q : Polynomial (MvPolynomial (Fin n) ℝ) := MvPolynomial.finSuccEquiv ℝ n P
    have hQ : Q ≠ 0 := by
      intro h
      exact hP ((MvPolynomial.finSuccEquiv ℝ n).injective (by simpa [Q] using h))
    have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    obtain ⟨v, hv⟩ := exists_real_eval_ne_zero_fin n Q.leadingCoeff hlc
    let q : Polynomial ℝ := Q.map (MvPolynomial.eval v)
    have hq : q ≠ 0 := by
      intro h
      have hc := congrArg (fun f : Polynomial ℝ => f.coeff Q.natDegree) h
      simp only [q, Polynomial.coeff_map, Polynomial.coeff_zero] at hc
      exact hv hc
    obtain ⟨r, hr⟩ := exists_real_ne_zero_poly q hq
    refine ⟨Fin.cons r v, ?_⟩
    rwa [MvPolynomial.eval_eq_eval_mv_eval']

/-- Every nonzero multivariate real polynomial on a finite index set is nonzero
    at some real assignment. -/
theorem exists_real_eval_ne_zero {α : Type*} [Fintype α]
    (P : MvPolynomial α ℝ) (hP : P ≠ 0) :
    ∃ v : α → ℝ, MvPolynomial.eval v P ≠ 0 := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let P' : MvPolynomial (Fin (Fintype.card α)) ℝ := MvPolynomial.rename e P
  have hP' : P' ≠ 0 := by
    intro h
    exact hP ((MvPolynomial.renameEquiv ℝ e).injective (by simpa [P'] using h))
  obtain ⟨v, hv⟩ := exists_real_eval_ne_zero_fin (Fintype.card α) P' hP'
  refine ⟨v ∘ e, ?_⟩
  simpa [P', MvPolynomial.eval_rename] using hv

/-- Evaluating a univariate specialization at x₀ recovers MvPolynomial.eval. -/
theorem eval_specialize {I : Type*} (P : MvPolynomial (Option I) ℝ) (x₀ : ℝ) (c : I → ℝ) :
    (MvPolynomial.eval₂ Polynomial.C
      (Option.elim' Polynomial.X (fun i => Polynomial.C (c i))) P).eval x₀ =
    MvPolynomial.eval (Option.elim' x₀ c) P := by
  induction P using MvPolynomial.induction_on with
  | h_C r => simp
  | h_add P Q hp hq => simp [hp, hq]
  | h_X P v hp =>
    cases v with
    | none => simp [hp]
    | some i => simp [hp]

/-- Final multivariate-polynomial separation theorem:
    No nonzero real polynomial P ∈ ℝ[x, Y_i] vanishes at all negative-axis
    samples x_k = -1/(k+1) of the normalized Euler derivatives.
    Neither sampling limits nor explicit witnesses need be assumed. -/
theorem separation_mvpoly {I : Type*} [Fintype I] [DecidableEq I]
    (t P₀ R : ℝ) (ht : 0 < t) (lt : t < 1) (hP₀ : 0 < P₀) (hR : 0 < R)
    (μ : ℕ → Spectrum) (limits : ordinary_limits μ)
    (up : ∀ m : ℕ, ∃ C : ℝ, ∃ N : ℕ, ∀ l ≥ N, invMoment (μ l) (2 * m) ≤ C)
    (low : ∀ m ≥ 3, ∀ᶠ l in atTop,
      Nonempty (Witness148.Board t P₀ R (invMoment (μ l) (2 * m)) m))
    (r : I → ℕ) (distinct : Function.Injective r) :
    ∃ (norm : ℝ) (g : I → DataSeq), 0 < norm ∧
      Tendsto (fun l => invMoment (μ l) 1) atTop (𝓝 norm) ∧
      (∀ i k, Tendsto (fun l => Isotropic148.obs (μ l) (r i) 0 k) atTop (𝓝 (g i k))) ∧
      ∀ P : MvPolynomial (Option I) ℝ, P ≠ 0 →
        ∃ k : ℕ, MvPolynomial.eval (Option.elim' (x k) (fun i => g i k / norm)) P ≠ 0 := by
  obtain ⟨norm, g, hpos, hnorm, hsamples, hsep⟩ :=
    separation_auto_samples t P₀ R ht lt hP₀ hR μ limits up low r distinct
  refine ⟨norm, g, hpos, hnorm, hsamples, ?_⟩
  intro P hP
  obtain ⟨p, hop, hval, hev⟩ := exists_expr P
  obtain ⟨v, hv⟩ := exists_real_eval_ne_zero P hP
  let x₀ : ℝ := v none
  let c : I → ℝ := fun i => v (some i)
  have heq : Option.elim' x₀ c = v := funext fun u => by cases u <;> rfl
  have hv' : MvPolynomial.eval (Option.elim' x₀ c) P ≠ 0 := by rwa [heq]
  let q : Polynomial ℝ := MvPolynomial.eval₂ Polynomial.C
    (Option.elim' Polynomial.X (fun i => Polynomial.C (c i))) P
  have hq : q ≠ 0 := by
    intro h0
    apply hv'
    rw [← eval_specialize P x₀ c]
    change q.eval x₀ = 0
    rw [h0, Polynomial.eval_zero]
  have hw : ∃ w : I → Series, ev w p ≠ 0 :=
    ⟨fun i => PowerSeries.C ℝ (c i), by rw [hev c]; exact polyToSeries_ne_zero hq⟩
  obtain ⟨k, hk⟩ := hsep p hop hw
  refine ⟨k, ?_⟩
  rwa [← hval (fun i k => g i k / norm) k]

#print axioms exists_real_eval_ne_zero
#print axioms separation_mvpoly
end
end WitnessPoly148
