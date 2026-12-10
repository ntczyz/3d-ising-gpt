import GraphSources105

namespace MarkedSource135
open GraphSources105
open scoped BigOperators

section
variable {V I : Type*} [DecidableEq V] [DecidableEq I]
variable (E M : Finset I) (a b : I → V)

abbrev Marked := {F : Finset I // F ⊆ E ∧ M ⊆ F ∧ ∀ v, Even (deg a b F v)}
abbrev Residual := {H : Finset I // H ⊆ E \ M ∧ ∀ v, Even (deg a b M v + deg a b H v)}

def removeMarked (inside : M ⊆ E) :
    Marked E M a b ≃ Residual E M a b where
  toFun F := ⟨F.1 \ M, by
    refine ⟨?_,?_⟩
    · intro i hi
      obtain ⟨hf,hm⟩ := Finset.mem_sdiff.mp hi
      exact Finset.mem_sdiff.mpr ⟨F.2.1 hf,hm⟩
    · intro v
      have d : Disjoint M (F.val \ M) := Finset.disjoint_left.mpr
        (fun _ hm h => (Finset.mem_sdiff.mp h).2 hm)
      unfold deg
      rw [← Finset.sum_union d, Finset.union_sdiff_of_subset F.2.2.1]
      exact F.2.2.2 v⟩
  invFun H := ⟨M ∪ H.1, by
    refine ⟨Finset.union_subset inside (fun _ hi => (Finset.mem_sdiff.mp (H.2.1 hi)).1),
      Finset.subset_union_left M H.val,?_⟩
    intro v
    have d : Disjoint M H.val := Finset.disjoint_left.mpr
      (fun _ hm h => (Finset.mem_sdiff.mp (H.2.1 h)).2 hm)
    simpa only [deg,Finset.sum_union d] using H.2.2 v⟩
  left_inv F := Subtype.ext (Finset.union_sdiff_of_subset F.2.2.1)
  right_inv H := by
    apply Subtype.ext
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hm|hi,hn⟩
      · exact (hn hm).elim
      · exact hi
    · exact fun hi => ⟨Or.inr hi,(Finset.mem_sdiff.mp (H.2.1 hi)).2⟩

theorem weight {R : Type*} [CommMonoid R] (w : I → R)
    (F : Marked E M a b) (inside : M ⊆ E) :
    F.1.prod w = M.prod w * ((removeMarked E M a b inside F).val).prod w := by
  change F.1.prod w = M.prod w * (F.val \ M).prod w
  have d : Disjoint M (F.val \ M) := Finset.disjoint_left.mpr
    (fun _ hm h => (Finset.mem_sdiff.mp h).2 hm)
  rw [← Finset.prod_union d, Finset.union_sdiff_of_subset F.2.2.1]

theorem marked_partition {R : Type*} [CommSemiring R]
    [Fintype (Marked E M a b)] [Fintype (Residual E M a b)]
    (w : I → R) (inside : M ⊆ E) :
    (∑ F : Marked E M a b, F.1.prod w) =
      M.prod w * ∑ H : Residual E M a b, H.1.prod w := by
  simp_rw [weight E M a b w _ inside]
  rw [← Finset.mul_sum]
  congr 1
  exact (removeMarked E M a b inside).sum_comp (fun H => H.1.prod w)

end
#print axioms removeMarked
#print axioms weight
#print axioms marked_partition
end MarkedSource135
