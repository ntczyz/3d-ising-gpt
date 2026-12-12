import Channel154Vector
import Bridge153
open Finset Tile148 Pauli149
open scoped Matrix BigOperators
noncomputable section
namespace Channel154
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def attach (t : ℝ) (E : Finset (I×I)) (G : Finset (J×J))
    (face : I → J) (b : Config I) : Mat J :=
  forward t G * Matrix.diagonal (fun y =>
    plane t E b * ∏ i, (1+t*spin (b i)*spin (y (face i))))

def contact (face : I → J) : I ↪ ((I⊕J)×(I⊕J)) where
  toFun i := (Sum.inl i,Sum.inr (face i))
  inj' := by intro i j h; exact Sum.inl.inj (congrArg Prod.fst h)

def joined (E : Finset (I×I)) (G : Finset (J×J)) (face : I → J) :=
  Bridge153.union E G ∪ univ.map (contact face)

theorem disjoint (E : Finset (I×I)) (G : Finset (J×J)) (face : I → J) :
    Disjoint (Bridge153.union E G) (univ.map (contact face)) := by
  rw [Finset.disjoint_left]
  intro e l r
  obtain ⟨x,_,rfl⟩ := mem_map.mp r
  rcases mem_union.mp l with p | p
  · obtain ⟨i,_,h⟩ := mem_map.mp p
    simp [Bridge153.leftEdge,contact] at h
  · obtain ⟨i,_,h⟩ := mem_map.mp p
    simp [Bridge153.rightEdge,contact] at h

theorem joined_plane (t : ℝ) (E : Finset (I×I)) (G : Finset (J×J)) (face : I → J)
    (y : Config (I⊕J)) :
    plane t (joined E G face) y =
      plane t E (y ∘ Sum.inl) * plane t G (y ∘ Sum.inr) *
      ∏ i,(1+t*spin (y (Sum.inl i))*spin (y (Sum.inr (face i)))) := by
  rw [plane,joined,prod_union (disjoint E G face),Bridge153.union,
    prod_union (Bridge153.separate E G),prod_map,prod_map,prod_map]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [mul_assoc]
  rfl

theorem forward_transfer (t : ℝ) (E : Finset (I×I)) (G : Finset (J×J)) (face : I → J)
    (x y : Config (I⊕J)) :
    forward t (joined E G face) x y =
      transfer (V t) (attach t E G face) (x ∘ Sum.inl, x ∘ Sum.inr)
        (y ∘ Sum.inl, y ∘ Sum.inr) := by
  simp only [forward,Matrix.mul_diagonal,joined_plane,Bridge153.vertical,transfer,attach,
    Function.comp_apply]
  ring

#print axioms disjoint
#print axioms joined_plane
#print axioms forward_transfer
end Channel154

