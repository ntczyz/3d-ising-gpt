import Mathlib.Data.Fin.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
namespace PrismMinor125

-- Six disjoint connected vertex sets, with an edge for all nine cross pairs.
structure K33Model {X : Type} (A : X → X → Prop) where
  member : Bool × Fin 3 → X → Prop
  disjoint : ∀ i j x, member i x → member j x → i=j
  inhabitedSet : ∀ i, ∃ x, member i x
  connectedSet : ∀ i x y, member i x → member i y →
    Relation.ReflTransGen (fun p q => member i p ∧ member i q ∧ A p q) x y
  cross : ∀ i j, ∃ x y, member (false,i) x ∧ member (true,j) y ∧ A x y

def prism {X : Type} (A : X → X → Prop) (p q : X × Fin 3) :=
  (p.2 = q.2 ∧ A p.1 q.1) ∨
  (p.1 = q.1 ∧ (p.2.val+1=q.2.val ∨ q.2.val+1=p.2.val))

def branchMinor {X : Type} (A : X → X → Prop) (c : X) (b : Fin 3 → X)
    (inj : Function.Injective b) (diff : ∀ j, c ≠ b j) (edge : ∀ j, A c (b j)) :
    K33Model (prism A) where
  member i p := if i.1 then p.1=b i.2 else p=(c,i.2)
  disjoint := by
    rintro ⟨s,i⟩ ⟨t,j⟩ ⟨x,k⟩
    cases s <;> cases t <;> simp <;> intro h
    · intro hi _ hj; exact hi.symm.trans hj
    · intro _ h'; exact (diff j (h.symm.trans h')).elim
    · intro h' _; exact (diff i (h'.symm.trans h)).elim
    · intro h'; exact inj (h.symm.trans h')
  inhabitedSet := by
    rintro ⟨s,i⟩
    cases s
    · exact ⟨(c,i),rfl⟩
    · exact ⟨(b i,0),rfl⟩
  connectedSet := by
    rintro ⟨s,i⟩ ⟨x,j⟩ ⟨y,k⟩
    cases s <;> simp
    · rintro rfl rfl rfl rfl; exact .refl
    · rintro rfl rfl
      have step (j k : Fin 3) (h : j.val+1=k.val ∨ k.val+1=j.val) :
          (b i,j).1=b i ∧ (b i,k).1=b i ∧ prism A (b i,j) (b i,k) :=
        ⟨rfl,rfl,Or.inr ⟨rfl,h⟩⟩
      fin_cases j <;> fin_cases k <;> first
        | exact .refl
        | exact .single (step _ _ (by decide))
        | exact .tail (.single (step _ 1 (by decide))) (step 1 _ (by decide))
  cross := by
    intro i j
    exact ⟨(c,i),(b j,i),rfl,rfl,Or.inl ⟨rfl,edge j⟩⟩
end PrismMinor125
