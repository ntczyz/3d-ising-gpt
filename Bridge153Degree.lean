import Bridge153
open scoped BigOperators Matrix
open Finset Tile148 Pauli149 Mirror150
noncomputable section
namespace Bridge153
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem left_cut (E : Finset (I × I)) (G : Finset (J × J)) (i : I) :
    cut (mask {Sum.inl i}) (union E G) = (cut (mask {i}) E).map (leftEdge I J) := by
  rw [cut,union,filter_union,filter_map,filter_map]
  simp [mask,cut,leftEdge,rightEdge,Function.comp_def]

theorem right_cut (E : Finset (I × I)) (G : Finset (J × J)) (j : J) :
    cut (mask {Sum.inr j}) (union E G) = (cut (mask {j}) G).map (rightEdge I J) := by
  rw [cut,union,filter_union,filter_map,filter_map]
  simp [mask,cut,leftEdge,rightEdge,Function.comp_def]

theorem degree_left (E : Finset (I × I)) (G : Finset (J × J)) (i : I) :
    degree (union E G) (Sum.inl i) = degree E i := by rw [degree,left_cut,card_map]; rfl

theorem degree_right (E : Finset (I × I)) (G : Finset (J × J)) (j : J) :
    degree (union E G) (Sum.inr j) = degree G j := by rw [degree,right_cut,card_map]; rfl

theorem degree_bound {E : Finset (I × I)} {G : Finset (J × J)} {D : ℕ}
    (he : ∀ i, degree E i ≤ D) (hg : ∀ j, degree G j ≤ D) (v : I ⊕ J) :
    degree (union E G) v ≤ D := by
  cases v with
  | inl i => rw [degree_left]; exact he i
  | inr j => rw [degree_right]; exact hg j

#print axioms degree_left
#print axioms degree_right
#print axioms degree_bound
end Bridge153
