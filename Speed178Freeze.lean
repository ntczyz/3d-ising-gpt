import Speed178Envelope
namespace Speed178
open Growth148 MovingPole148 Minimal148 Finset Polynomial
open scoped BigOperators
noncomputable section
variable {a : ℕ → ℝ} {I J : Type*} [DecidableEq I]

theorem ordinary_allowed (h : Moment a) (p : Relation I) (hp : bounded p) :
    allowed a p := by
  induction p with
  | con x => exact bounded_slower h x hp
  | var _ => trivial
  | add _ _ u v => exact ⟨u hp.1,v hp.2⟩
  | mul _ _ u v => exact ⟨u hp.1,v hp.2⟩

theorem diff_ok (h : Moment a) (i : I) (p : Relation I) (hb : allowed a p) :
    allowed a (diff i p) := by
  induction p with
  | con => exact ordinary_allowed h _ bounded_zero
  | var j =>
    rw [diff]
    split
    · exact ordinary_allowed h _ bounded_one
    · exact ordinary_allowed h _ bounded_zero
  | add p q hp hq => exact ⟨hp hb.1,hq hb.2⟩
  | mul p q hp hq =>
    rw [diff]
    split_ifs
    · exact ⟨hb.1,hq hb.2⟩
    · exact ⟨hp hb.1,hb.2⟩
    · exact ⟨⟨hp hb.1,hb.2⟩,⟨hb.1,hq hb.2⟩⟩

variable [Fintype I]
theorem reduce_slow (h : Moment a) (f w : I → Series) (p : Relation I) (hb : allowed a p)
    (rel : ev f p = 0) (witness : ev w p ≠ 0) :
    ∃ q : Relation I, allowed a q ∧ ev f q = 0 ∧ ∃ i, grad f q i ≠ 0 := by
  classical
  have hp : line f w p ≠ 0 := by
    intro bad
    apply witness
    rw [← (endpoints f w p).2,bad,eval_zero]
  let candidate := fun q : Relation I => allowed a q ∧ ev f q = 0 ∧ line f w q ≠ 0
  have exists_degree : ∃ n, ∃ q : Relation I, candidate q ∧ size q = n :=
    ⟨size p,p,⟨hb,rel,hp⟩,rfl⟩
  obtain ⟨q,⟨bq,zero,nonzero⟩,degree⟩ := Nat.find_spec exists_degree
  refine ⟨q,bq,zero,?_⟩
  by_contra! singular
  have vanish (i : I) : line f w (diff i q) = 0 := by
    by_cases sz : size q = 0
    · exact line_zero _ _ _ _ sz
    have smaller : size (diff i q) < Nat.find exists_degree := by
      have bound := decreases i q
      omega
    by_contra hn
    apply Nat.find_min exists_degree smaller
    exact ⟨diff i q,⟨diff_ok h i q bq,(ev_diff f i q).trans (singular i),hn⟩,rfl⟩
  have flat : derivative (line f w q) = 0 := by simp [chain,vanish]
  have same := eq_C_of_derivative_eq_zero flat
  have at_zero := (endpoints f w q).1.trans zero
  rw [same,eval_C] at at_zero
  exact nonzero (same.trans (by rw [at_zero,map_zero]))

theorem free_slow {a : ℕ → ℝ} (h : Moment a)
    (r : I → ℕ) (dist : Function.Injective r) {c : ℝ} (hc : 0 < c) (M : ℕ)
    (fast : ∀ m ≥ M, c * (m:ℝ)^3 ≤ Real.log (a (2*m)))
    (p : Relation I) (hb : allowed a p)
    (witness : ∃ w : I → Series, ev w p ≠ 0) :
    ev (jets a r) p ≠ 0 := by
  intro rel
  obtain ⟨w,hw⟩ := witness
  obtain ⟨q,hq,zero,nz⟩ := reduce_slow h _ w p hb rel hw
  exact euler_narrow h r dist hc M fast q hq nz zero


def freeze (val : J → Series) : Relation (I ⊕ J) → Relation I
  | .con x => .con x
  | .var (.inl i) => .var i
  | .var (.inr j) => .con (val j)
  | .add p q => .add (freeze val p) (freeze val q)
  | .mul p q => .mul (freeze val p) (freeze val q)

theorem freeze_eval (f : I → Series) (v : J → Series) (p : Relation (I ⊕ J)) :
    ev f (freeze v p)=ev (Sum.elim f v) p := by
  induction p with
  | con => rfl
  | var i => cases i <;> rfl
  | add p q hp hq => simp only [freeze,ev,hp,hq]
  | mul p q hp hq => simp only [freeze,ev,hp,hq]

theorem freeze_allowed (h : Moment a) (v : J → Series) (sv : ∀ j,slower a (v j))
    (p : Relation (I ⊕ J)) (hp : bounded p) : allowed a (freeze v p) := by
  induction p with
  | con x => exact bounded_slower h x hp
  | var i => cases i with
      | inl => trivial
      | inr j => exact sv j
  | add _ _ u v => exact ⟨u hp.1,v hp.2⟩
  | mul _ _ u v => exact ⟨u hp.1,v hp.2⟩

def other (f : I → Series) : Relation (I ⊕ J) → Relation J
  | .con x => .con x
  | .var (.inl i) => .con (f i)
  | .var (.inr j) => .var j
  | .add p q => .add (other f p) (other f q)
  | .mul p q => .mul (other f p) (other f q)

theorem other_eval (f : I → Series) (v : J → Series) (p : Relation (I ⊕ J)) :
    ev v (other f p)=ev (Sum.elim f v) p := by
  induction p with
  | con => rfl
  | var i => cases i <;> rfl
  | add p q hp hq => simp only [other,ev,hp,hq]
  | mul p q hp hq => simp only [other,ev,hp,hq]

theorem other_bounded (f : I → Series) (hf : ∀ i,bounded (I:=J) (.con (f i)))
    (p : Relation (I ⊕ J)) (hp : bounded p) : bounded (other f p) := by
  induction p with
  | con x => exact hp
  | var i => cases i with
      | inl i => exact hf i
      | inr => trivial
  | add _ _ u v => exact ⟨u hp.1,v hp.2⟩
  | mul _ _ u v => exact ⟨u hp.1,v hp.2⟩

theorem pair_free [Fintype J] [DecidableEq J] {b : ℕ → ℝ}
    (h : Moment a) (k : Moment b)
    (r : I → ℕ) (s : J → ℕ) (ri : Function.Injective r) (si : Function.Injective s)
    {c d : ℝ} (hc : 0<c) (hd : 0<d) (M N : ℕ)
    (fast : ∀ m ≥ M,c*(m:ℝ)^3 ≤ Real.log (a (2*m)))
    (grow : ∀ m ≥ N,d*(m:ℝ)^3 ≤ Real.log (b (2*m)))
    (gap : ∀ j,slower a (jets b s j))
    (p : Relation (I ⊕ J)) (hp : bounded p)
    (v : I → Series) (hv : ∀ i,bounded (I:=J) (.con (v i)))
    (w : J → Series) (nz : ev (Sum.elim v w) p ≠ 0) :
    ev (Sum.elim (jets a r) (jets b s)) p ≠ 0 := by
  rw [←freeze_eval]
  apply free_slow h r ri hc M fast _ (freeze_allowed h _ gap _ hp)
  refine ⟨v,?_⟩
  rw [freeze_eval,←other_eval]
  exact euler_free k s si hd N grow _ (other_bounded v hv _ hp) ⟨w,by rw [other_eval];exact nz⟩

#print axioms free_slow
#print axioms pair_free
end
end Speed178
