import Fold163Flat
open Finset Tile148 Classical Fold160 Fold161 Fold162
open scoped BigOperators
noncomputable section
namespace Fold163
variable {n : ℕ}

def through (p : ArrayC (n+1)) (e : Key n) : C :=
  match e.2 with
  | none => mul (seam p false e.1) (seam p true e.1)
  | some _ => (1,0)

def first (p : ArrayC (n+1)) (S : Finset (Key n)) (e : Key n) :=
  pair (decide (e ∈ S)) (lower p false e) (lower p true e)

theorem resolve (p : ArrayC (n+1)) (S : Finset (Key n)) (e : Key n) :
    adjust p S e=mul (first p S e) (through p e) := by
  obtain ⟨v,_|i⟩ := e <;> simp [adjust,through,first,pair,update,Fold160.mul]

theorem through_M (p : ArrayC (n+1)) :
    M (through p) = ∏ v,mass (mul (seam p false v) (seam p true v)) := by
  rw [M,Fintype.prod_prod_type]
  refine prod_congr rfl (fun v _ => ?_)
  rw [Fintype.prod_option]
  simp [through,mass]

def scale (p : ArrayC (n+1)) := ∏ e,copies (lower p false e) (lower p true e)

theorem adjust_flat {p : ArrayC (n+1)} (u : allFlat p) (S : Finset (Key n)) :
    allFlat (adjust p S) := by
  intro e
  rw [resolve]
  apply flat_mul (flat_pair _ (u _) (u _))
  obtain ⟨v,_|i⟩ := e
  · exact flat_mul (u _) (u _)
  · exact Or.inr (Or.inl rfl)

theorem first_intact {p : ArrayC (n+1)} {S : Finset (Key n)} (v : intact (adjust p S)) :
    intact (first p S) := by
  intro e h
  exact v e (by rw [resolve,h];simp [Fold160.mul])

theorem mass_balance {p : ArrayC (n+1)} (u : allFlat p) {S : Finset (Key n)}
    (v : intact (adjust p S)) : scale p * M (adjust p S)=M p := by
  rw [M_split,←through_M]
  have a : M (adjust p S)=M (first p S)*M (through p) := by
    simp only [M,resolve,mass_mul,prod_mul_distrib]
  rw [a,←mul_assoc]
  congr 1
  rw [scale,M,M,M,←prod_mul_distrib,←prod_mul_distrib]
  exact prod_congr rfl (fun e _ => balance _ (u _) (u _) (first_intact v e))

def nextBoth (p : ArrayC (n+1)) : Finset (Key n) :=
  univ.filter (fun e => (rich (lower p false e) ∧ rich (lower p true e)) ∨ rich (through p e))

theorem next_eq {p : ArrayC (n+1)} (h : positive p) {S : Finset (Key n)}
    (v : intact (adjust p S)) : both (adjust p S)=nextBoth p := by
  ext e
  have f : nn (first p S e) := by
    rw [first,pair]
    split
    · exact ⟨mul_nonneg (h _).2 (h _).1,mul_nonneg (h _).1 (h _).2⟩
    · exact ⟨mul_nonneg (h _).1 (h _).1,mul_nonneg (h _).2 (h _).2⟩
  have t : nn (through p e) := by
    obtain ⟨v,_|i⟩ := e
    · exact nn_mul (h _) (h _)
    · exact ⟨zero_le_one,le_rfl⟩
  have w := v e
  rw [resolve] at w
  simp only [both,nextBoth,mem_filter,mem_univ,true_and]
  change rich (adjust p S e) ↔ _
  rw [resolve,rich_mul f t w,first,rich_pair]

#print axioms mass_balance
#print axioms next_eq
end Fold163
