import Fold163Profile
open Finset Tile148 Classical Fold160 Fold161 Fold162
open scoped BigOperators
noncomputable section
namespace Fold163
variable {n : ℕ}

theorem merged_pass {p : ArrayC n} (h : positive p) (a : passes p) : passes (merge p) := by
  rw [precisely (nn_merge h),←merged]
  exact (precisely h).mp a

theorem merged_shape {p q : ArrayC n} (h : positive p) (k : positive q)
    (a : passes p) (b : passes q) (g : both p=both q) :
    both (merge p)=both (merge q) := by
  have j {r : ArrayC n} (l : positive r) (s : passes r) (e : Key n) :
      rich (merge r e) ↔ rich (forwardPart r e) ∨ rich (reversePart r (back e)) := by
    apply rich_mul _ _ ((merged_pass l s).1 e)
    · rw [forwardPart]
      split
      · exact l e
      · exact ⟨zero_le_one,le_rfl⟩
    · rw [reversePart]
      split
      · exact ⟨zero_le_one,le_rfl⟩
      · exact l (back e)
  ext e
  simp only [both,mem_filter,mem_univ,true_and]
  change rich (merge p e) ↔ rich (merge q e)
  rw [j h a,j k b]
  cases x : ahead e <;> cases y : ahead (back e) <;>
    simp only [forwardPart,reversePart,x,y,if_true,Bool.false_eq_true,if_false,shape g]

theorem support_ok {p : ArrayC (n+1)} {T : Finset (Key n)} (g : T∈good p) :
    strip T ∈ (support p).powerset := by
  rw [mem_powerset]
  intro e j
  obtain ⟨u,v⟩ := mem_filter.mp j
  apply mem_filter.mpr
  refine ⟨mem_filter.mpr ⟨mem_univ _,v⟩,?_⟩
  intro z
  apply first_intact (mem_filter.mp g).2.1 e
  simp [first,pair,u,z]

theorem lift {p : ArrayC (n+1)} {S : Finset (Key n)} (h : S ∈ survivors p) :
    complete S ∈ good (merge p) := by
  obtain ⟨i,j⟩ := mem_filter.mp h
  have z : S∈(allowed n).powerset :=
    mem_powerset.mpr (Subset.trans (mem_powerset.mp i) (filter_subset _ _))
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),valid _ ((allowed_iff _).mp z)⟩,j⟩

theorem correspond (p : ArrayC (n+1)) : (survivors p).card = (good (merge p)).card := by
  apply card_bij' (fun S _ => complete S) (fun T _ => strip T)
  · exact fun _ => lift
  · intro T g
    have h := (mem_filter.mp (mem_filter.mp g).1).2
    exact mem_filter.mpr ⟨support_ok g,by rw [redo T h];exact (mem_filter.mp g).2⟩
  · intro S i
    have z : S∈(allowed n).powerset :=
      mem_powerset.mpr (Subset.trans (mem_powerset.mp (mem_filter.mp i).1) (filter_subset _ _))
    rw [undo,(allowed_iff S).mp z]
  · exact fun T g => redo T (mem_filter.mp (mem_filter.mp g).1).2

theorem same_branching {p q : ArrayC (n+1)} (h : positive p) (k : positive q)
    (a : passes p) (b : passes q) (g : both p=both q) :
    (survivors p).card=(survivors q).card := by
  rw [correspond,correspond]
  exact same_number (nn_merge h) (nn_merge k) (merged_pass h a) (merged_pass k b)
    (merged_shape h k a b g)

#print axioms merged_shape
#print axioms correspond
#print axioms same_branching
end Fold163
