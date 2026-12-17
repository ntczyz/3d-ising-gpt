import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Ring
set_option autoImplicit false
namespace Port219
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

def parities (S : Finset V) (c : V→ℕ) :=
  ∀i,c i%2=(if i∈S then 1 else 0)

theorem countLegs (S : Finset V) (c : V→ℕ) (h : parities S c) :
    (∑i,c i)=S.card+2*(∑i,c i/2) := by
  calc
    _ = ∑i,((if i∈S then 1 else 0)+2*(c i/2)) := by
      apply sum_congr rfl
      intro i _
      rw [←h i,Nat.mod_add_div]
    _ = _ := by
      rw [sum_add_distrib,←mul_sum,←sum_filter]
      simp

theorem mixLate (S : Finset V) (c : V→ℕ) (h : parities S c) (split : ∃i,2≤c i) :
    S.card+2 ≤ ∑i,c i := by
  obtain ⟨i,p⟩ := split
  have a : c i/2 ≤ ∑j,c j/2 := by
    have z := univ.sum_erase_add (fun j=>c j/2) (mem_univ i)
    rw [←z];exact Nat.le_add_left _ _
  rw [countLegs S c h]
  omega

theorem minimum (S : Finset V) (c : V→ℕ) (h : parities S c)
    (p : (∑i,c i)<S.card+2) : ∀i,c i=(if i∈S then 1 else 0) := by
  intro i
  have l : c i<2 := by
    by_contra w
    exact (not_le.mpr p) (mixLate S c h ⟨i,Nat.le_of_not_lt w⟩)
  rw [←h i,Nat.mod_eq_of_lt l]

theorem budget (n L H B : ℕ) (j : n*H+B<L) :
    n*(L+H)+B < (n+1)*L := by
  rw [Nat.mul_add,Nat.add_mul,one_mul]
  omega

theorem mixedCost (S : Finset V) (c : V→ℕ) (h : parities S c) (split : ∃i,2≤c i)
    (L H B n : ℕ) (p : S.card*H+B<L) (q : (∑i,c i)*L ≤ n) :
    S.card*(L+H)+B<n := by
  have a := mixLate S c h split
  exact lt_of_lt_of_le (budget _ _ _ _ p)
    (le_trans (Nat.mul_le_mul_right _ (show S.card+1 ≤ ∑ i,c i by omega)) q)

theorem larger (n l h b a d : ℕ) (q : 0<n) (j : l+h+b<a) (k : n*a≤d) :
    n*(l+h)+b<d := by
  have e := Nat.mul_le_mul_right b q
  have g := Nat.mul_lt_mul_of_pos_left j q
  rw [Nat.mul_add n (l+h)] at g
  change 1*b≤n*b at e
  rw [one_mul] at e
  omega

#print axioms countLegs
#print axioms mixLate
#print axioms minimum
#print axioms budget
#print axioms mixedCost
#print axioms larger
end Port219
