import Mixed179Join
namespace Mixed179
open MovingPole148 BoundaryJet148 NoEquation148 Stride174Poly Stride174Complex
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {v : ℝ} {u : I → Series}

theorem real_samples (b : Bundle v u) (f : I → DataSeq) (hj : ∀ i, Jet (f i) (u i))
    (P : MvPolynomial (Option I) ℝ) (hP : P≠0) :
    ∃ k, MvPolynomial.eval (Option.elim' (x k) (fun i => f i k)) P ≠ 0 := by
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
  obtain ⟨hp,ok⟩ := NoEquation148.standard p hop
  by_contra! hzero
  apply b.free p hp c (by rw [hev c]; exact polyToSeries_ne_zero hq)
  exact formal_relation read f _ hj p ok (fun k => by rw [hval]; exact hzero k)

set_option maxHeartbeats 800000 in
theorem complex_samples (b : Bundle v u) (f : I → DataSeq) (hj : ∀ i, Jet (f i) (u i))
    (P : MvPolynomial (Option I) ℂ) (hP : P≠0) :
    ∃ k, MvPolynomial.eval (fun i =>
      ((Option.elim' (x k) (fun j => f j k) i : ℝ) : ℂ)) P ≠ 0 := by
  have sep := real_samples b f hj
  rcases complex_nonzero_split P hP with h1 | h2
  · obtain ⟨k,hk⟩ := sep _ h1
    exact ⟨k,fun e => hk (complex_vanish_implies_real P (Option.elim' (x k) (fun i => f i k)) e).1⟩
  · obtain ⟨k,hk⟩ := sep _ h2
    exact ⟨k,fun e => hk (complex_vanish_implies_real P (Option.elim' (x k) (fun i => f i k)) e).2⟩


#print axioms real_samples
#print axioms complex_samples
end
end Mixed179
