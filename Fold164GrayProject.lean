import Fold164GrayPin
open Fold160 Finset Classical Function
noncomputable section
namespace Fold164.Gray
variable {n : ℕ}

def allLifts (h : Fin n) (p : Node n → Prop) (x : Node n) :=
  ∀ b, p (update x h b)
def projected (h : Fin n) (p : Node n → Prop) (x : Node n) :=
  ∃ b, p (update x h b)

theorem lift_pin (s : Finset (Fin n)) (z : Node n) (h : Fin n) (x : Node n) :
    allLifts h (pin s z) x ↔ h ∉ s ∧ pin s z x := by
  constructor
  · intro g
    refine ⟨?_,by simpa using g (x h)⟩
    intro a
    have r := (g true h a).trans (g false h a).symm
    simp at r
  · rintro ⟨a,b⟩ v j hj
    have ne : j≠h := by rintro rfl; contradiction
    simpa [ne] using b j hj

theorem proj_pin (s : Finset (Fin n)) (z : Node n) (h : Fin n) :
    projected h (pin s z) = pin (s.erase h) z := by
  funext x
  apply propext
  constructor
  · rintro ⟨b,g⟩ j hj
    obtain ⟨ne,e⟩ := mem_erase.mp hj
    simpa [ne] using g j e
  · intro g
    refine ⟨z h,?_⟩
    intro j hj
    by_cases ne : j=h
    · subst j; simp
    simpa [ne] using g j (mem_erase.mpr ⟨ne,hj⟩)

def after : List (Fin n) → (Node n → Prop) → Node n → Prop
  | [],p => p
  | h::l,p => allLifts h (after l p)

theorem after_pin (s : Finset (Fin n)) (z : Node n) (l : List (Fin n)) (x : Node n) :
    after l (pin s z) x ↔ (∀ h ∈ l,h ∉ s) ∧ pin s z x := by
  induction l generalizing x with
  | nil => simp [after]
  | cons h l ih =>
    simp only [after,allLifts,ih,List.forall_mem_cons]
    constructor
    · intro g
      have q := (lift_pin s z h x).mp (fun b => (g b).2)
      exact ⟨⟨q.1,(g false).1⟩,q.2⟩
    · rintro ⟨⟨u,v⟩,r⟩ b
      exact ⟨v,(lift_pin s z h x).mpr ⟨u,r⟩ b⟩

def target (i : Fin n) : Node n := fun j => decide (j.val=i.val+1)

def edge (i : Fin n) (x : Node n) := x i=false ∧ low i x

theorem edge_pin (i : Fin n) : edge i = pin (Ici i) (target i) := by
  funext x
  apply propext
  constructor
  · rintro ⟨a,b⟩ j hj
    rcases (mem_Ici.mp hj).eq_or_lt with e|e
    · subst j; simp [target,a]
    exact b j e
  · intro g
    exact ⟨by simpa [target] using g i (mem_Ici.mpr le_rfl),
      fun j h => g j (mem_Ici.mpr h.le)⟩

theorem edge_shape (i : Fin n) (l : List (Fin n)) (x : Node n) :
    after l (edge i) x ↔ (∀ h ∈ l,h<i) ∧ edge i x := by
  rw [edge_pin,after_pin]
  simp

theorem edge_card (i : Fin n) : size (edge i) = 2^i.val := by
  rw [edge_pin]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < (2:ℕ)^(Ici i).card by positivity)
  rw [density,←pow_add,Fin.card_Ici,Nat.sub_add_cancel i.isLt.le]

theorem edge_project (i h : Fin n) :
    size (projected h (edge i)) = if i ≤ h then 2 * 2^i.val else 2^i.val := by
  by_cases e : i ≤ h
  · rw [if_pos e,←edge_card,edge_pin,proj_pin]
    have mem := mem_Ici.mpr e
    simpa [insert_erase mem] using twice ((Ici i).erase h) (target i) h (not_mem_erase _ _)
  · rw [if_neg e,←edge_card,edge_pin,proj_pin,erase_eq_of_not_mem (by simpa using e)]

theorem edge_after (i : Fin n) (l : List (Fin n)) :
    after l (edge i) = if ∀ h ∈ l,h<i then edge i else fun _ => False := by
  funext x
  split <;> simp_all [edge_shape]

theorem projected_mass (i h : Fin n) (l : List (Fin n)) :
    size (projected h (after l (edge i))) =
      if ∀ k ∈ l,k<i then (if i ≤ h then 2 * 2^i.val else 2^i.val) else 0 := by
  rw [edge_after]
  split
  · exact edge_project _ _
  · have z : projected h (fun _ => False) = fun _ => False := by funext _; simp [projected]
    simp [z,size]

#print axioms edge_shape
#print axioms edge_card
#print axioms projected_mass
end Fold164.Gray

