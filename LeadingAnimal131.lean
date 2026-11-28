import Catalogue131

namespace LeadingAnimal131
open Sparse57 (Point)
open Incident102 (Edge tip)
open CubicSupport131 AnimalSize131 Linked131
open scoped BigOperators

def pulse (s : Finset Point) (e : Edge) : Nat := if e∈boundary s then 1 else 0

theorem sum_pulse (s : Finset Point) (t : Finset Edge) (h : boundary s⊆t) :
    (∑ e∈t,pulse s e)=per s := by
  simp [pulse,Finset.sum_boole,Finset.inter_eq_right.mpr h,per]

theorem union_bound (a b : Finset Point) : boundary (a∪b)⊆boundary a∪boundary b := by
  intro e
  simp only [Finset.mem_union,mem_boundary]
  tauto

theorem inter_bound (a b : Finset Point) : boundary (a∩b)⊆boundary a∪boundary b := by
  intro e
  simp only [Finset.mem_inter,Finset.mem_union,mem_boundary]
  tauto

theorem submodular (a b : Finset Point) : per (a∪b)+per (a∩b)≤per a+per b := by
  let t := boundary a∪boundary b
  rw [←sum_pulse _ t (union_bound _ _),←sum_pulse _ t (inter_bound _ _),
    ←sum_pulse a t (Finset.subset_union_left _ _),←sum_pulse b t (Finset.subset_union_right _ _),
    ←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  by_cases p : e.1∈a <;> by_cases q : tip e∈a <;> by_cases r : e.1∈b <;> by_cases s : tip e∈b <;>
    simp [pulse,mem_boundary,p,q,r,s]

theorem separate {a b : Finset Point} (eqn : per (a∪b)=per a+per b) : Disjoint a b ∧ Apart a b := by
  have cut := submodular a b
  have dis := Finset.disjoint_iff_inter_eq_empty.mpr ((ground _).mp (show per (a∩b)=0 by omega))
  have h := Finset.card_le_card (union_bound a b)
  have tally := Finset.card_union_add_card_inter (boundary a) (boundary b)
  change (boundary (a∪b)).card=(boundary a).card+(boundary b).card at eqn
  have disEdge : Disjoint (boundary a) (boundary b) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
  refine ⟨dis,fun e => ?_⟩
  have noshare (p : Point) : ¬(p∈a ∧ p∈b) := fun h => Finset.disjoint_left.mp dis h.1 h.2
  have noncommon : ¬(e∈boundary a ∧ e∈boundary b) :=
    fun h => Finset.disjoint_left.mp disEdge h.1 h.2
  rw [mem_boundary,mem_boundary] at noncommon
  have hp := noshare e.1
  have hq := noshare (tip e)
  tauto

theorem no_edge {a b : Finset Point} {p q : Point} (h : Apart a b) (e : Adj p q)
    (hp : p∈a) (hq : q∈b) : False := by
  obtain ⟨f,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := e
  · exact (h f).1 ⟨hp,hq⟩
  · exact (h f).2 ⟨hq,hp⟩

theorem one_side {s a b : Finset Point} (g : Grow s) (sep : Apart a b) (cover : s⊆a∪b) :
    s⊆a ∨ s⊆b := by
  induction g with
  | one p =>
    rcases Finset.mem_union.mp (cover (Finset.mem_singleton_self p)) with ha|hb
    · exact Or.inl (Finset.singleton_subset_iff.mpr ha)
    · exact Or.inr (Finset.singleton_subset_iff.mpr hb)
  | @add s _ p q hp edge ih =>
    have hq := Finset.mem_union.mp (cover (Finset.mem_insert_self _ _))
    rcases ih ((Finset.subset_insert _ _).trans cover) with left|right
    · exact Or.inl (Finset.insert_subset (hq.resolve_right (no_edge sep edge (left hp))) left)
    · have rev : Apart b a := fun e => ⟨(sep e).2,(sep e).1⟩
      exact Or.inr (Finset.insert_subset (hq.resolve_left (no_edge rev edge (right hp))) right)

theorem strict {a b : Finset Point} (ha : a.Nonempty) (hb : b.Nonempty) (g : Grow (a∪b)) :
    per (a∪b)<per a+per b := by
  apply lt_of_le_of_ne (subadd _ _)
  intro e
  obtain ⟨dis,sep⟩ := separate e
  rcases one_side g sep Finset.Subset.rfl with left|right
  · obtain ⟨p,hp⟩ := hb
    exact Finset.disjoint_left.mp dis (left (Finset.mem_union_right _ hp)) hp
  · obtain ⟨p,hp⟩ := ha
    exact Finset.disjoint_left.mp dis hp (right (Finset.mem_union_left _ hp))

theorem leading {s : Finset Point} (g : Grow s) :
    Orbit131.weight (per s) s=2*(per s:ℝ) := by
  unfold Orbit131.weight
  rw [phi,atom,if_pos rfl,mul_one,sub_eq_self]
  apply Finset.sum_eq_zero
  intro j _
  unfold mix
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  by_cases covers : a∪b=s
  · rw [if_pos covers]
    by_cases hit : per s-j.val=per a
    · rw [atom,if_pos hit,one_mul]
      by_cases eb : b=∅
      · subst b
        change phi per s j.val ∅=0
        rw [Orbit131.ambient_weight (Finset.empty_subset s),Catalogue131.weight_empty]
      · have hb := Finset.nonempty_iff_ne_empty.mpr eb
        have ha : a.Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty.mp h,(ground ∅).mpr rfl] at hit
          have lt := j.isLt
          omega
        have gap := strict ha hb (covers ▸ g)
        rw [covers] at gap
        have lt := j.isLt
        exact cost_cutoff _ _ _ (by omega)
    · rw [atom,if_neg hit,zero_mul]
  · rw [if_neg covers]

end LeadingAnimal131
