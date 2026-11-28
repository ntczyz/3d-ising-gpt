import RectGas130

namespace RectGas130
open scoped BigOperators
noncomputable section

def around : Bond → Finset (Finset Bond)
  | .x i j k => {xy (i,j,k), xy (i,j-1,k), xz (i,j,k), xz (i,j,k-1)}
  | .y i j k => {xy (i,j,k), xy (i-1,j,k), yz (i,j,k), yz (i,j,k-1)}
  | .z i j k => {xz (i,j,k), xz (i-1,j,k), yz (i,j,k), yz (i,j-1,k)}

theorem surrounding_face {X Y Z : Nat} {a : Bond} {f : Finset Bond}
    (hf : f∈(grid X Y Z).faces) (ha : a∈f) : f∈around a := by
  change f∈(_∪_)∪_ at hf
  simp only [Finset.mem_union,Finset.mem_image] at hf
  rcases hf with (⟨⟨i,j,k⟩,_,rfl⟩|⟨⟨i,j,k⟩,_,rfl⟩)|⟨⟨i,j,k⟩,_,rfl⟩
  all_goals
    simp only [xy,xz,yz,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> simp [around]

theorem face_four {X Y Z : Nat} {f : Finset Bond} (hf : f∈(grid X Y Z).faces) : f.card≤4 := by
  change f∈(_∪_)∪_ at hf
  simp only [Finset.mem_union,Finset.mem_image] at hf
  rcases hf with (⟨⟨i,j,k⟩,_,rfl⟩|⟨⟨i,j,k⟩,_,rfl⟩)|⟨⟨i,j,k⟩,_,rfl⟩
  all_goals exact Finset.card_le_four

def incident (X Y Z : Nat) (a : Bond) := (grid X Y Z).faces.filter (a∈·)
def neighbors (X Y Z : Nat) (a : Bond) := (incident X Y Z a).biUnion (·.erase a)

theorem neighbors_iff {X Y Z : Nat} {a b : Bond} :
    b∈neighbors X Y Z a ↔ b≠a ∧ (grid X Y Z).Touch a b := by
  simp only [neighbors,incident,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_erase,WallGas130.Grid.Touch]
  constructor
  · rintro ⟨f,⟨hf,ha⟩,ne,hb⟩
    exact ⟨ne,Or.inr ⟨f,hf,ha,hb⟩⟩
  · rintro ⟨ne,rfl|⟨f,hf,ha,hb⟩⟩
    · exact (ne rfl).elim
    · exact ⟨f,⟨hf,ha⟩,ne,hb⟩

theorem degree12 (X Y Z : Nat) (a : Bond) : (neighbors X Y Z a).card≤12 := by
  have four : (incident X Y Z a).card≤4 := by
    apply (Finset.card_le_card (s:=incident X Y Z a) (t:=around a) _).trans
    · cases a <;> exact Finset.card_le_four
    · intro f hf
      exact surrounding_face (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2
  calc
    _ ≤ ∑ f ∈ incident X Y Z a,(f.erase a).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ incident X Y Z a,3 := by
      apply Finset.sum_le_sum
      intro f mem
      obtain ⟨hf,ha⟩ := Finset.mem_filter.mp mem
      rw [Finset.card_erase_of_mem ha]
      have bound := face_four hf
      omega
    _ ≤ 12 := by simp; omega

def boundary (X Y Z : Nat) (u p : Finset Bond) :=
  (u\p) ∩ p.biUnion (neighbors X Y Z)

theorem boundary_iff {X Y Z : Nat} {a : Bond} {u p : Finset Bond} :
    a∈boundary X Y Z u p ↔ a∈u ∧ a∉p ∧ ∃ x∈p,(grid X Y Z).Touch x a := by
  simp only [boundary,Finset.mem_inter,Finset.mem_sdiff,Finset.mem_biUnion,neighbors_iff]
  constructor
  · rintro ⟨⟨hu,hp⟩,x,hx,_,he⟩
    exact ⟨hu,hp,x,hx,he⟩
  · rintro ⟨hu,hp,x,hx,he⟩
    exact ⟨⟨hu,hp⟩,x,hx,(fun eq => hp (eq.symm ▸ hx)),he⟩

theorem boundary12 (X Y Z : Nat) (u p : Finset Bond) :
    (boundary X Y Z u p).card≤12*p.card := by
  calc
    _ ≤ (p.biUnion (neighbors X Y Z)).card := Finset.card_le_card (Finset.inter_subset_right _ _)
    _ ≤ ∑ a∈p,(neighbors X Y Z a).card := Finset.card_biUnion_le
    _ ≤ ∑ _∈p,12 := Finset.sum_le_sum (fun a _ => degree12 X Y Z a)
    _ = _ := by simp [Nat.mul_comm]

end
end RectGas130
