import Mirror150Physical
open scoped BigOperators Matrix
open Finset Tile148 Pauli149 Mirror150
noncomputable section
namespace Bridge153
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def leftEdge (I J : Type*) : (I × I) ↪ ((I ⊕ J) × (I ⊕ J)) where
  toFun e := (Sum.inl e.1, Sum.inl e.2)
  inj' := by intro a b e; simpa [Prod.ext_iff] using e

def rightEdge (I J : Type*) : (J × J) ↪ ((I ⊕ J) × (I ⊕ J)) where
  toFun e := (Sum.inr e.1, Sum.inr e.2)
  inj' := by intro a b e; simpa [Prod.ext_iff] using e

def union (E : Finset (I × I)) (G : Finset (J × J)) :
    Finset ((I ⊕ J) × (I ⊕ J)) :=
  E.map (leftEdge I J) ∪ G.map (rightEdge I J)

theorem separate (E : Finset (I × I)) (G : Finset (J × J)) :
    Disjoint (E.map (leftEdge I J)) (G.map (rightEdge I J)) := by
  rw [Finset.disjoint_left]
  intro e l r
  obtain ⟨x,_,rfl⟩ := mem_map.mp l
  obtain ⟨y,_,h⟩ := mem_map.mp r
  simp [leftEdge,rightEdge] at h

theorem edges (E : Finset (I × I)) (G : Finset (J × J)) :
    (union E G).card=E.card+G.card := by rw [union,card_union_of_disjoint (separate E G),card_map,card_map]

theorem plane (q : ℝ) (E : Finset (I × I)) (G : Finset (J × J)) (x : Config (I ⊕ J)) :
    boltzmann q (union E G) x =
    boltzmann q E (x ∘ Sum.inl) * boltzmann q G (x ∘ Sum.inr) := by
  rw [boltzmann,union,prod_union (separate E G),prod_map,prod_map]
  rfl

theorem diagonal (q : ℝ) (hq : 0<q)
    (E : Finset (I × I)) (G : Finset (J × J)) (x : Config (I ⊕ J)) :
    half q (union E G) x = half q E (x ∘ Sum.inl) * half q G (x ∘ Sum.inr) := by
  have p : 0 ≤ boltzmann q E (x ∘ Sum.inl) := by
    rw [←half_square _ hq]; exact sq_nonneg _
  rw [half,plane,Real.sqrt_mul p]
  rfl

theorem vertical (t : ℝ) (x y : Config (I ⊕ J)) :
    V t x y = V t (x ∘ Sum.inl) (y ∘ Sum.inl) * V t (x ∘ Sum.inr) (y ∘ Sum.inr) := by
  rw [V,Matrix.of_apply,Fintype.prod_sum_type]
  rfl

theorem tensor (t q : ℝ) (hq : 0<q) (E : Finset (I × I)) (G : Finset (J × J))
    (x y : Config (I ⊕ J)) :
    T t q (union E G) x y =
      T t q E (x ∘ Sum.inl) (y ∘ Sum.inl) * T t q G (x ∘ Sum.inr) (y ∘ Sum.inr) := by
  simp only [T,Matrix.mul_diagonal,Matrix.diagonal_mul,diagonal q hq,vertical]
  ring

#print axioms edges
#print axioms plane
#print axioms diagonal
#print axioms tensor
end Bridge153
