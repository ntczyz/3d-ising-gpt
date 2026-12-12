import Fold161Parity
open Finset Tile148 Classical Fold160
open scoped BigOperators
noncomputable section
namespace Fold161
variable {n : ℕ}

def strip (T : Finset (Key n)) := T.filter (fun e => e.2 ≠ none)
def complete (S : Finset (Key n)) : Finset (Key n) :=
  univ.filter (fun e => if e.2=none then mono read S (test e.1) = -1 else e ∈ S)

theorem unary (T : Finset (Key n)) (i : Node n) :
    mono read T (test i) =
      mono read (strip T) (test i) * (if (i,none) ∈ T then -1 else 1) := by
  rw [mono,mono,strip,←prod_filter_mul_prod_filter_not T (fun e : Key n => e.2 ≠ none)]
  congr 1
  by_cases h : (i,none) ∈ T
  · rw [if_pos h,prod_eq_single_of_mem (i,none) (by simp [h])]
    · simp [Fold160.read,spin,test]
    · rintro ⟨v,b⟩ he g
      simp only [mem_filter,ne_eq,not_not] at he
      have z : v≠i := by intro e; exact g (Prod.ext e he.2)
      simp [Fold160.read,he.2,spin,test,z]
  · rw [if_neg h]
    apply prod_eq_one
    rintro ⟨v,b⟩ he
    simp only [mem_filter,ne_eq,not_not] at he
    have z : v≠i := by
      intro e
      have r : (v,b)=(i,none) := Prod.ext e he.2
      exact h (r ▸ he.1)
    simp [Fold160.read,he.2,spin,test,z]

theorem forced (T : Finset (Key n)) :
    even read T ↔ ∀ i,(i,none) ∈ T ↔ mono read (strip T) (test i) = -1 := by
  rw [local_test]
  apply forall_congr'
  intro i
  rw [unary]
  rcases sign (strip T) (test i) with h|h <;> by_cases j : (i,none) ∈ T <;> norm_num [j,h]

theorem undo (S : Finset (Key n)) : strip (complete S)=strip S := by
  ext e
  by_cases h : e.2=none <;> simp [strip,complete,h]

theorem redo (T : Finset (Key n)) (h : even read T) : complete (strip T)=T := by
  ext ⟨v,_|i⟩
  · simp only [complete,mem_filter,mem_univ,true_and,if_true]
    exact ((forced T).mp h v).symm
  · simp [complete,strip]

theorem valid (S : Finset (Key n)) (h : strip S=S) : even read (complete S) := by
  rw [forced,undo,h]
  intro i
  simp [complete]

#print axioms unary
#print axioms forced
#print axioms redo
#print axioms valid
end Fold161
