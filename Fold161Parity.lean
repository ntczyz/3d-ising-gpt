import Corner160Box
open Finset Tile148 Classical Fold160
open scoped BigOperators
noncomputable section
namespace Fold161
variable {n : ℕ}
def test (i : Node n) : Config (Node n) := fun j => decide (j=i)

theorem single (x : Config (Node n)) (j : Node n) :
    spin (x j) = ∏ i,if x i then spin (test i j) else 1 := by
  rw [prod_eq_single j]
  · cases h : x j <;> simp [test,h,spin]
  · intro i _ h
    simp [test,spin,Ne.symm h]
  · simp

theorem by_site (x : Config (Node n)) (e : Key n) :
    read e x = ∏ i,if x i then read e (test i) else 1 := by
  obtain ⟨j,_|k⟩ := e
  · exact single x j
  · change spin (x j) * spin (x (toggle k j))=_
    rw [single x j,single x (toggle k j),←prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    cases x i <;> simp [Fold160.read]

theorem local_test (S : Finset (Key n)) :
    even read S ↔ ∀ i, mono read S (test i)=1 := by
  refine ⟨fun h i => h (test i),fun h x => ?_⟩
  rw [mono]
  simp only [by_site x]
  rw [prod_comm]
  apply prod_eq_one
  intro i _
  cases x i
  · simp
  · simpa only [mono,if_true] using h i

theorem sign (S : Finset (Key n)) (x : Config (Node n)) :
    mono read S x = 1 ∨ mono read S x = -1 := by
  have h : mono read S x ^ 2=1 := by rw [mono,←prod_pow]; simp [read_sq]
  exact sq_eq_one_iff.mp h

#print axioms local_test
#print axioms sign
end Fold161
