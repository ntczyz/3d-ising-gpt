import FiberSize131
import Projection130
import Place131

namespace AnimalSize131
open Sparse57 (Point)
open Incident102 (Edge tip)
open CubicSupport131 FiberSize131 Linked131
open scoped BigOperators
noncomputable section
def Adj (p q : Point) := ∃ e : Edge,(e.1=p ∧ tip e=q) ∨ (e.1=q ∧ tip e=p)
inductive Grow : Finset Point → Prop
  | one (p : Point) : Grow {p}
  | add {s : Finset Point} (old : Grow s) (p q : Point) (hp : p∈s) (edge : Adj p q) : Grow (insert q s)
theorem inhabited {s : Finset Point} (h : Grow s) : s.Nonempty := by
  cases h with
  | one p => exact ⟨p,Finset.mem_singleton_self p⟩
  | add _ _ q _ _ => exact ⟨q,Finset.mem_insert_self _ _⟩

theorem grow_nonzero {s u : Finset Point} (hs : s.Nonempty) (hu : s⊆u) (k : Nat)
    (nz : phi per u k s≠0) : Grow s := by
  have enlarge (n : Nat) : ∀ t⊆s,(s\t).card≤n → Grow t → Grow s := by
    induction n with
    | zero =>
      intro t ht small g
      have e : s\t=∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero small)
      exact (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp e) ht) ▸ g
    | succ n ih =>
      intro t ht small g
      by_cases h : s\t=∅
      · exact (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h) ht) ▸ g
      obtain ⟨p,hp,q,hq,e⟩ : ∃ p∈t,∃ q∈s\t,Adj p q := by
        by_contra! no
        have sep : Apart t (s\t) := by
          intro e
          exact ⟨fun z => no _ z.1 _ z.2 ⟨e,Or.inl ⟨rfl,rfl⟩⟩,
            fun z => no _ z.2 _ z.1 ⟨e,Or.inr ⟨rfl,rfl⟩⟩⟩
        have cover : t∪(s\t)=s := Finset.union_sdiff_of_subset ht
        have zero := disconnected_zero (cover.symm ▸ hu) Finset.disjoint_sdiff (inhabited g)
          (Finset.nonempty_iff_ne_empty.mpr h) sep k
        exact nz (cover ▸ zero)
      have ss : s\(insert q t) ⊂ s\t := by
        refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨q,hq,?_⟩
        · intro x hx
          obtain ⟨hx,off⟩ := Finset.mem_sdiff.mp hx
          exact Finset.mem_sdiff.mpr ⟨hx,fun h => off (Finset.mem_insert_of_mem h)⟩
        · simp
      have dec := Finset.card_lt_card ss
      exact ih (insert q t) (Finset.insert_subset (Finset.mem_sdiff.mp hq).1 ht)
        (by omega) (.add g p q hp e)
  obtain ⟨p,hp⟩ := hs
  exact enlarge _ {p} (Finset.singleton_subset_iff.mpr hp) le_rfl (.one p)

theorem coordinate_step (d : Fin 3) {p q : Point} (h : Adj p q) :
    axis d p≤axis d q+1 ∧ axis d q≤axis d p+1 := by
  rcases h with ⟨⟨⟨i,j,k⟩,v⟩,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;>
    fin_cases v <;> fin_cases d <;> simp [tip,axis] <;> omega

theorem face_step (d : Fin 3) {p q : Point} (h : Adj p q) :
    (face d q).1=(face d p).1 ∨ (face d q).2=(face d p).2 := by
  rcases h with ⟨⟨⟨i,j,k⟩,v⟩,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;>
    fin_cases v <;> fin_cases d <;> simp [tip,face]

theorem planar {s : Finset Point} (g : Grow s) (d : Fin 3) : Projection130.Grow (proj s d) := by
  induction g with
  | one p => simpa [proj] using Projection130.Grow.single (face d p)
  | add _ p q hp e ih =>
    rw [proj,Finset.image_insert]
    apply Projection130.Grow.add ih
    have hit := Finset.mem_image_of_mem (face d) hp
    rcases face_step d e with h|h
    · exact Or.inl (h ▸ Finset.mem_image_of_mem Prod.fst hit)
    · exact Or.inr (h ▸ Finset.mem_image_of_mem Prod.snd hit)

def layers (s : Finset Point) (d : Fin 3) := s.image (axis d)
theorem layer_bound (s : Finset Point) (g : Grow s) :
    4*((layers s 0).card+(layers s 1).card+(layers s 2).card)≤ per s+6 := by
  have h0 := Projection130.projection_count _ (planar g 0)
  have h1 := Projection130.projection_count _ (planar g 1)
  have h2 := Projection130.projection_count _ (planar g 2)
  have h3 := projections s
  simp [proj,Finset.image_image,face,Function.comp_def,Fin.sum_univ_succ] at h0 h1 h2 h3
  change 4*((s.image (fun x : Point => x.1)).card+(s.image (fun x : Point => x.2.1)).card+
    (s.image (fun x : Point => x.2.2)).card)≤per s+6
  omega

def Interval (s : Finset ℤ) := ∀ a∈s,∀ b∈s,∀ c,a≤c → c≤b → c∈s
theorem layers_interval {s : Finset Point} (g : Grow s) (d : Fin 3) : Interval (layers s d) := by
  induction g with
  | one p =>
    intro a ha b hb c hl hu
    simp [layers] at ha hb ⊢
    omega
  | @add t _ p q hp edge ih =>
    have step := coordinate_step d edge
    have here : axis d p∈layers t d := Finset.mem_image_of_mem _ hp
    change Interval ((insert q t).image (axis d))
    rw [Finset.image_insert]
    intro a ha b hb c hl hu
    rcases Finset.mem_insert.mp ha with rfl|ha <;> rcases Finset.mem_insert.mp hb with rfl|hb
    · exact Finset.mem_insert.mpr (Or.inl (by omega))
    · by_cases e : c=axis d q
      · exact Finset.mem_insert.mpr (Or.inl e)
      · exact Finset.mem_insert_of_mem (ih _ here b hb c (by omega) hu)
    · by_cases e : c=axis d q
      · exact Finset.mem_insert.mpr (Or.inl e)
      · exact Finset.mem_insert_of_mem (ih a ha _ here c hl (by omega))
    · exact Finset.mem_insert_of_mem (ih a ha b hb c hl hu)

theorem layer_card (s : Finset Point) (g : Grow s) (d : Fin 3) :
    (layers s d).card=
      ((layers s d).max' ((inhabited g).image _) - (layers s d).min' ((inhabited g).image _)+1).toNat := by
  let a := layers s d
  have ne : a.Nonempty := (inhabited g).image _
  have int := layers_interval g d
  have e : a=Finset.Icc (a.min' ne) (a.max' ne) := by
    ext x
    rw [Finset.mem_Icc]
    exact ⟨fun hx => ⟨Finset.min'_le _ _ hx,Finset.le_max' _ _ hx⟩,
      fun h => int _ (Finset.min'_mem _ ne) _ (Finset.max'_mem _ ne) x h.1 h.2⟩
  refine (congrArg Finset.card e).trans ?_
  rw [Int.card_Icc]
  congr 1
  change a.max' ne+1-a.min' ne=a.max' ne-a.min' ne+1
  omega

theorem cutoff {s u : Finset Point} (hs : s.Nonempty) (hu : s⊆u) (k : Nat) (nz : phi per u k s≠0) :
    4*((layers s 0).card+(layers s 1).card+(layers s 2).card)≤k+6 := by
  have cost : per s≤k := le_of_not_gt (fun h => nz (cost_cutoff _ _ _ h))
  exact (layer_bound s (grow_nonzero hs hu k nz)).trans (Nat.add_le_add_right cost _)

theorem span_cutoff {s u : Finset Point} (hs : s.Nonempty) (hu : s⊆u) (k : Nat) (nz : phi per u k s≠0) :
    4*(Place131.span s hs Place131.X+Place131.span s hs Place131.Y+Place131.span s hs Place131.Z)≤k+6 := by
  have h := cutoff hs hu k nz
  have g := grow_nonzero hs hu k nz
  rw [layer_card s g 0,layer_card s g 1,layer_card s g 2] at h
  exact h
end
end AnimalSize131
