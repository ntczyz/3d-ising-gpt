import Mixed179Bundle
namespace Mixed179
open Growth148 MovingPole148 Stride174 Filter PowerSeries
open Speed178 (Band slower freeze_eval freeze_allowed other_eval other_bounded L U)
noncomputable section
variable {a : ℕ → ℝ} {w r : ℕ} {I : Type}
variable {l u v z : ℝ}

theorem over_slower (base : Band a l u)
    (f : I → Series) (slow : ∀ i, slower (envelope a w) (f i))
    (p : Relation (Idx w r ⊕ I)) (hp : bounded p)
    (nonflat : ∃ x : Idx w r → Series, ev (Sum.elim x f) p ≠ 0) :
    ev (Sum.elim (sectionJet a w r) f) p ≠ 0 := by
  obtain ⟨c,hc,M,fast⟩ := fast_even base
  rw [←freeze_eval]
  apply mixed_free base.moment w r hc M fast _
    (freeze_allowed (env_moment base.moment w) f slow _ hp)
  obtain ⟨x,hx⟩ := nonflat
  exact ⟨x,by rw [freeze_eval]; exact hx⟩

/-- Add one faster block of any width. All derivative orders are allowed.
The old bundle can itself be built by this rule. -/
theorem prepend (base : Band a l u) (block : Band (envelope a w) v v)
    {f : I → Series} (old : Bundle z f) (gap : v<z) (r : ℕ) :
    Bundle v (Sum.elim (sectionJet a w r) f) := by
  constructor
  · intro b _ _ hb lt i
    cases i with
    | inl i => exact section_slow hb base.moment block lt i
    | inr i => exact old.limit hb (lt.trans gap) i
  · intro p hp c nz
    apply over_slower base f (old.limit block gap) p hp
    let s : Idx w r → Series := fun i => PowerSeries.C ℝ (c (.inl i))
    let d : I → ℝ := fun i => c (.inr i)
    have hs : ∀ i, bounded (I:=I) (.con (s i)) := fun i =>
      (NoEquation148.standard (I:=I) (.con (s i)) (Or.inr ⟨c (.inl i),rfl⟩)).1
    have eq : Sum.elim s (fun j => PowerSeries.C ℝ (d j)) =
        (fun i => PowerSeries.C ℝ (c i)) := funext (fun i => by cases i <;> rfl)
    refine ⟨s,?_⟩
    rw [←other_eval]
    apply old.free _ (other_bounded s hs p hp) d
    rw [other_eval, eq]
    exact nz

theorem many_terminals {t : ℝ} {m : ℕ} (p : 0<t) (h : t≤1/4) (hm : 8≤m)
    (base : Band a l u) (fine : Band (envelope a w) ((L t)^m) ((U t)^m))
    (y : I → ℝ) (len j : I → ℕ) (b : I → ℕ → ℝ)
    (short : ∀ i, len i ≤ m) (path : ∀ i, t^(len i) ≤ y i)
    (flip : ∀ i, ((1-t)/(1+t))^6*(1+y i) ≤ 1-y i)
    (coarse : ∀ i, Band (b i) (L (y i)) (U (y i)))
    (P : Relation (Idx w r ⊕ I)) (hp : bounded P)
    (nonflat : ∃ x : Idx w r → Series, ev (Sum.elim x
       (fun i => jets (b i) (fun k : ℕ => k) (j i))) P ≠ 0) :
    ev (Sum.elim (sectionJet a w r) (fun i => jets (b i) (fun k : ℕ => k) (j i))) P ≠ 0 := by
  exact over_slower base _ (fun i => band_slow fine (coarse i)
    (gap p h hm (short i) (path i) (flip i)) (j i)) P hp nonflat

#print axioms over_slower
#print axioms prepend
#print axioms many_terminals
end
end Mixed179
