import Words160
open Finset Tile148
open scoped BigOperators Classical
noncomputable section
namespace Words160
variable {I J L B : Type*}

def linked (E : L → I × I) (S : Finset L) (x y : I) :=
  ∃ e ∈ S,(E e).1=x ∧ (E e).2=y

def parts (E : L → I × I) (S : Finset L) : Setoid I where
  r := EqvGen (linked E S)
  iseqv := ⟨EqvGen.refl,fun h => EqvGen.symm _ _ h,
    fun h k => EqvGen.trans _ _ _ h k⟩

abbrev Components (E : L → I × I) (S : Finset L) := Quotient (parts E S)
def component (E : L → I × I) (S : Finset L) : I → Components E S := Quotient.mk _

theorem canonical (E : L → I × I) (S : Finset L) : Contracts (component E S) E S := by
  constructor
  · exact fun x => Quotient.exists_rep x
  · intro e he
    apply Quotient.sound
    exact EqvGen.rel _ _ (show linked E S _ _ from ⟨e,he,rfl,rfl⟩)
  · intro A a i j h
    have r : EqvGen (linked E S) i j := Quotient.exact h
    clear h
    induction r with
    | rel x y k =>
      obtain ⟨e,he,rfl,rfl⟩ := k
      exact a e he
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h k => exact h.trans k

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {q : I → J} {E : L → I × I} {S : Finset L}

theorem size (c : Contracts q E S) : Fintype.card J ≤ Fintype.card I :=
  Fintype.card_le_of_surjective _ c.onto

theorem strict_size (c : Contracts q E S) {e : L} (he : e∈S) (ne : (E e).1≠(E e).2) :
    Fintype.card J < Fintype.card I :=
  Fintype.card_lt_of_surjective_not_injective q c.onto (fun u => ne (u (c.link _ he)))

theorem canonical_sum (t : ℝ) (E : L → I × I) (S T : Finset L) (φ : B → I)
    (H : Finset B) (P : Finset I) :
    (∑ A : Config I,if pinned P A then
        active t E S A*bare t E T A*field t φ H A else 0) =
      (2*t)^S.card*partition t (edges (component E S) E) T (component E S ∘ φ) H
        (P.image (component E S)) :=
  double_contract (canonical E S) t T φ H P

theorem strictly_smaller (E : L → I × I) (S : Finset L)
    {e : L} (he : e∈S) (ne : (E e).1≠(E e).2) :
    Fintype.card (Components E S)<Fintype.card I := strict_size (canonical E S) he ne

#print axioms canonical
#print axioms canonical_sum
#print axioms strictly_smaller
end Words160
