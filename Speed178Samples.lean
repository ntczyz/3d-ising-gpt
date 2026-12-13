import Speed178Cubic
import Stride174Complex
namespace Speed178
open Growth148 MovingPole148 BoundaryJet148 NoEquation148 Stride174Poly Stride174Complex
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {a b : ℕ → ℝ}

theorem real_samples {A B D : ℝ} (pos : 0<A) (gap : B<A) (bp : 0<D)
    (h : Moment a) (g : Moment b) (M : ℕ)
    (ha : ∀ n ≥ M, A*(n:ℝ)^3 ≤ Real.log (a n))
    (hb : ∀ n ≥ M, Real.log (b n) ≤ B*(n:ℝ)^3)
    (lb : ∀ n ≥ M, D*(n:ℝ)^3 ≤ Real.log (b n))
    (r : I → ℕ) (s : J → ℕ) (ri : Function.Injective r) (si : Function.Injective s)
    (f : I ⊕ J → DataSeq) (hj : ∀ i, Jet (f i) (Sum.elim (jets a r) (jets b s) i))
    (P : MvPolynomial (Option (I ⊕ J)) ℝ) (hP : P≠0) :
    ∃ k, MvPolynomial.eval (Option.elim' (x k) (fun i => f i k)) P ≠ 0 := by
  obtain ⟨p, hop, hval, hev⟩ := exists_expr P
  obtain ⟨v, hv⟩ := exists_real_eval_ne_zero P hP
  let x₀ : ℝ := v none
  let c : I ⊕ J → ℝ := fun i => v (some i)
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
  let u : I → Growth148.Series := fun i => PowerSeries.C ℝ (c (.inl i))
  let w : J → Growth148.Series := fun i => PowerSeries.C ℝ (c (.inr i))
  have eq : Sum.elim u w = (fun i => PowerSeries.C ℝ (c i)) :=
    funext fun i => by cases i <;> rfl
  have hu : ∀ i, bounded (I:=J) (.con (u i)) := fun i =>
    (NoEquation148.standard (I:=J) (.con (u i)) (Or.inr ⟨c (.inl i),rfl⟩)).1
  have nz : ev (Sum.elim u w) p ≠ 0 := by
    rw [eq, hev c]
    exact polyToSeries_ne_zero hq
  obtain ⟨hp,ok⟩ := NoEquation148.standard p hop
  by_contra! hzero
  apply joint pos gap bp h g M ha hb lb r s ri si p hp u hu w nz
  exact formal_relation read f _ hj p ok (fun k => by rw [hval]; exact hzero k)

set_option maxHeartbeats 800000 in
theorem complex_samples {A B D : ℝ} (pos : 0<A) (gap : B<A) (bp : 0<D)
    (h : Moment a) (g : Moment b) (M : ℕ)
    (ha : ∀ n ≥ M, A*(n:ℝ)^3 ≤ Real.log (a n))
    (hb : ∀ n ≥ M, Real.log (b n) ≤ B*(n:ℝ)^3)
    (lb : ∀ n ≥ M, D*(n:ℝ)^3 ≤ Real.log (b n))
    (r : I → ℕ) (s : J → ℕ) (ri : Function.Injective r) (si : Function.Injective s)
    (f : I ⊕ J → DataSeq) (hj : ∀ i, Jet (f i) (Sum.elim (jets a r) (jets b s) i))
    (P : MvPolynomial (Option (I ⊕ J)) ℂ) (hP : P≠0) :
    ∃ k, MvPolynomial.eval (fun v =>
      ((Option.elim' (x k) (fun i => f i k) v : ℝ) : ℂ)) P ≠ 0 := by
  have sep := real_samples pos gap bp h g M ha hb lb r s ri si f hj
  rcases complex_nonzero_split P hP with h1 | h2
  · obtain ⟨k,hk⟩ := sep _ h1
    exact ⟨k,fun e => hk (complex_vanish_implies_real P (Option.elim' (x k) (fun i => f i k)) e).1⟩
  · obtain ⟨k,hk⟩ := sep _ h2
    exact ⟨k,fun e => hk (complex_vanish_implies_real P (Option.elim' (x k) (fun i => f i k)) e).2⟩

#print axioms real_samples
#print axioms complex_samples
end
end Speed178
