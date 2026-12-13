import Speed178Samples
import Speed178Graph
namespace Speed178
open Growth148 BoundaryJet148 Filter
noncomputable section

abbrev Idx (n : ℕ) := Fin n ⊕ Fin n
def expansion (a b : ℕ → ℝ) (n : ℕ) := Sum.elim
  (jets a (fun i : Fin n => i.val)) (jets b (fun i : Fin n => i.val))
def sample {n : ℕ} (f : Idx n → DataSeq) (k : ℕ) (v : Option (Idx n)) : ℂ :=
  ((Option.elim' (x k) (fun i => f i k) v : ℝ) : ℂ)

def related (a b : ℕ → ℝ) : Prop :=
  ∃ (n : ℕ) (f : Idx n → DataSeq), (∀ i, Jet (f i) (expansion a b n i)) ∧
    ∃ P : MvPolynomial (Option (Idx n)) ℂ, P≠0 ∧
      ∀ k, MvPolynomial.eval (sample f k) P = 0

variable {a b : ℕ → ℝ}
theorem mirror (rel : related a b) : related b a := by
  obtain ⟨n,f,hf,P,hP,h0⟩ := rel
  let e : Option (Idx n) ≃ Option (Idx n) := Equiv.optionCongr (Equiv.sumComm _ _)
  let g : Idx n → DataSeq := fun i => f i.swap
  refine ⟨n,g,?_,MvPolynomial.rename e P,?_,?_⟩
  · intro i
    cases i with
    | inl j => exact hf (.inr j)
    | inr j => exact hf (.inl j)
  · intro bad
    apply hP
    exact (MvPolynomial.renameEquiv ℂ e).injective (by simpa using bad)
  · intro k
    have iden : (sample g k) ∘ e = sample f k := by
      funext v
      cases v with
      | none => rfl
      | some i => cases i <;> rfl
    rw [MvPolynomial.eval_rename,iden,h0]

/-- Endpoints are exponentials of minus six times the cubic rates.
No identification with the pressure is used. -/
structure Band (a : ℕ → ℝ) (l u : ℝ) : Prop where
  moment : Moment a
  lp : 0<l
  up : 0<u
  small : u<1
  low : ∀ A : ℝ, A < -Real.log u/6 → ∀ᶠ n : ℕ in atTop, A*(n:ℝ)^3 ≤ Real.log (a n)
  high : ∀ B : ℝ, -Real.log l/6 < B → ∀ᶠ n : ℕ in atTop, Real.log (a n) ≤ B*(n:ℝ)^3

theorem compare {l u L U : ℝ} (fine : Band a l u) (coarse : Band b L U)
    (rel : related a b) : L≤u := by
  by_contra! h
  have gg := Real.log_lt_log fine.up h
  have fa := Real.log_neg fine.up fine.small
  have fb := Real.log_neg coarse.up coarse.small
  obtain ⟨B,hB,b1⟩ := exists_between (show -Real.log L/6 < -Real.log u/6 by linarith)
  obtain ⟨A,a1,hA⟩ := exists_between (show max B 0 < -Real.log u/6 from
    max_lt b1 (by linarith))
  obtain ⟨D,pd,hD⟩ := exists_between (show 0 < -Real.log U/6 by linarith)
  obtain ⟨M,hm⟩ := eventually_atTop.1 ((fine.low A hA).and
    ((coarse.high B hB).and (coarse.low D hD)))
  obtain ⟨n,f,hf,P,hP,h0⟩ := rel
  obtain ⟨k,hk⟩ := complex_samples ((le_max_right B 0).trans_lt a1)
    ((le_max_left B 0).trans_lt a1) pd fine.moment coarse.moment M
    (fun i hi => (hm i hi).1) (fun i hi => (hm i hi).2.1) (fun i hi => (hm i hi).2.2)
    (fun i : Fin n => i.val) (fun i : Fin n => i.val)
    Fin.val_injective Fin.val_injective f hf P hP
  exact hk (h0 k)

theorem exact_scale {w v : ℝ} {m : ℕ} (fine : Band a (w^m) (w^m))
    (coarse : Band b v v) (rel : related a b) : v = w^m :=
  le_antisymm (compare fine coarse rel) (compare coarse fine (mirror rel))

theorem necessary {t y : ℝ} {m : ℕ} (fine : Band a ((L t)^m) ((U t)^m))
    (coarse : Band b (L y) (U y)) (rel : related a b) : overlap t y m :=
  ⟨compare fine coarse rel,compare coarse fine (mirror rel)⟩

theorem excludes_short {t y : ℝ} {m l : ℕ} (fine : Band a ((L t)^m) ((U t)^m))
    (coarse : Band b (L y) (U y)) (p : 0<t) (h : t≤1/4) (hm : 8≤m)
    (small : l≤m) (path : t^l ≤ y) (flip : ((1-t)/(1+t))^6*(1+y) ≤ 1-y) :
    ¬ related a b :=
  fun rel => short_terminal p h hm small path flip (necessary fine coarse rel)

theorem excludes_finite {E : Type} [DecidableEq E] {t : ℝ} {m : ℕ}
    (p : 0<t) (h : t≤1/4) (hm : 8≤m)
    (P : Finset E) (np : 1≤P.card) {D O : Finset (Finset E)} (empty : ∅ ∈ D)
    (parity : ∀ A ∈ D, toggle P A ∈ O) (minimal : ∀ A ∈ O, P.card ≤ A.card)
    (tiny : (O.card:ℝ)*t < (1/2:ℝ)^m)
    (fine : Band a ((L t)^m) ((U t)^m))
    (coarse : Band b (L (mass t O / mass t D)) (U (mass t O / mass t D))) :
    ¬ related a b :=
  fun rel => finite_graph p h hm P np empty parity minimal tiny (necessary fine coarse rel)

#print axioms mirror
#print axioms compare
#print axioms exact_scale
#print axioms necessary
#print axioms excludes_short
#print axioms excludes_finite
end
end Speed178
