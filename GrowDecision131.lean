import LeadingAnimal131
namespace GrowDecision131
open Sparse57 (Point)
open Incident102 (tip)
open AnimalSize131 CubicSupport131

def near (p q : Point) := ∃ d : Fin 3,tip (p,d)=q ∨ tip (q,d)=p
instance (p q : Point) : Decidable (near p q) := inferInstanceAs (Decidable (∃ d : Fin 3,_ ∨ tip (q,d)=p))
theorem near_adj {p q : Point} : near p q ↔ Adj p q := by
  constructor
  · rintro ⟨d,h|h⟩
    · exact ⟨(p,d),Or.inl ⟨rfl,h⟩⟩
    · exact ⟨(q,d),Or.inr ⟨rfl,h⟩⟩
  · rintro ⟨⟨u,d⟩,⟨rfl,h⟩|⟨rfl,h⟩⟩
    · exact ⟨d,Or.inl h⟩
    · exact ⟨d,Or.inr h⟩

def wave (s t : Finset Point) := s.filter fun q => q∉t ∧ ∃ p∈t,near p q
theorem wave_grow {s t : Finset Point} (g : Grow t) : Grow (t∪wave s t) := by
  have enlarge (u : Finset Point) (sub : u⊆wave s t) : Grow (t∪u) := by
    induction u using Finset.induction_on with
    | empty => simpa using g
    | @insert q u _off ih =>
      obtain ⟨p,hp,e⟩ := (Finset.mem_filter.mp (sub (Finset.mem_insert_self _ _))).2.2
      have old := ih ((Finset.subset_insert _ _).trans sub)
      simpa [Finset.union_insert] using Grow.add old p q (Finset.mem_union_left _ hp) (near_adj.mp e)
  exact enlarge _ Finset.Subset.rfl

theorem escape {s t : Finset Point} (g : Grow s) (sub : t⊆s) (ne : t.Nonempty) (pr : t≠s) :
    (wave s t).Nonempty := by
  by_contra empty
  have sep : Apart t (s\t) := by
    intro e
    constructor
    · rintro ⟨p,r⟩
      obtain ⟨q,off⟩ := Finset.mem_sdiff.mp r
      exact empty ⟨_,Finset.mem_filter.mpr ⟨q,off,_,p,near_adj.mpr ⟨e,Or.inl ⟨rfl,rfl⟩⟩⟩⟩
    · rintro ⟨r,p⟩
      obtain ⟨q,off⟩ := Finset.mem_sdiff.mp r
      exact empty ⟨_,Finset.mem_filter.mpr ⟨q,off,_,p,near_adj.mpr ⟨e,Or.inr ⟨rfl,rfl⟩⟩⟩⟩
  have cover : s⊆t∪(s\t) := by rw [Finset.union_sdiff_of_subset sub]
  rcases LeadingAnimal131.one_side g sep cover with small|out
  · exact pr (Finset.Subset.antisymm sub small)
  · obtain ⟨p,hp⟩ := ne
    exact (Finset.mem_sdiff.mp (out (sub hp))).2 hp

def flood : Nat → Finset Point → Finset Point → Bool
  | 0,s,t => decide (t=s)
  | n+1,s,t => if t=s then true else
    let u := wave s t
    if u.Nonempty then flood n s (t∪u) else false

theorem sound (n : Nat) {s t : Finset Point} (g : Grow t) (h : flood n s t=true) : Grow s := by
  induction n generalizing t with
  | zero => simpa [flood] using (of_decide_eq_true h : t=s) ▸ g
  | succ n ih =>
    by_cases e : t=s
    · exact e ▸ g
    · by_cases w : (wave s t).Nonempty
      · exact ih (wave_grow g) (by simpa [flood,e,w] using h)
      · simp [flood,e,w] at h

theorem complete (n : Nat) {s t : Finset Point} (g : Grow s) (sub : t⊆s)
    (ne : t.Nonempty) (fuel : (s\t).card≤n) : flood n s t=true := by
  induction n generalizing t with
  | zero =>
    have z : s\t=∅ := Finset.card_eq_zero.mp (by omega)
    exact decide_eq_true (Finset.Subset.antisymm sub (Finset.sdiff_eq_empty_iff_subset.mp z))
  | succ n ih =>
    by_cases eqn : t=s
    · simp [flood,eqn]
    · obtain ⟨q,hq⟩ := escape g sub ne eqn
      have w : (wave s t).Nonempty := ⟨q,hq⟩
      have more : s\(t∪wave s t) ⊂ s\t := by
        apply (Finset.ssubset_iff_of_subset ?_).mpr
        · refine ⟨q,?_,?_⟩
          · have hit := Finset.mem_filter.mp hq
            exact Finset.mem_sdiff.mpr ⟨hit.1,hit.2.1⟩
          · simp [hq]
        · intro p hp
          obtain ⟨inside,out⟩ := Finset.mem_sdiff.mp hp
          exact Finset.mem_sdiff.mpr ⟨inside,fun ch => out (Finset.mem_union_left _ ch)⟩
      have d := Finset.card_lt_card more
      simp only [flood,if_neg eqn,if_pos w]
      exact ih (Finset.union_subset sub (Finset.filter_subset _ _)) (ne.mono (Finset.subset_union_left _ _)) (by omega)

def connected (s : Finset Point) : Bool :=
  decide s.Nonempty && decide (∀ p∈s,flood s.card s {p}=true)
theorem connected_iff (s : Finset Point) : connected s=true ↔ Grow s := by
  simp only [connected,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨p,hp⟩,all⟩
    exact sound _ (.one p) (all p hp)
  · intro g
    exact ⟨inhabited g,fun p hp => complete _ g (Finset.singleton_subset_iff.mpr hp)
      (Finset.singleton_nonempty _) (Finset.card_le_card (Finset.sdiff_subset _ _))⟩

end GrowDecision131
