import Fold161Cycles
open Finset Tile148 Classical Fold160 Fold161
open scoped BigOperators symmDiff
noncomputable section
namespace Fold162
variable {n : ℕ}
local notation "Kset" => Finset (Key n)

def coeff (p : ArrayC n) (S : Kset) (e : Key n) := if e ∈ S then (p e).2 else (p e).1
def weight (p : ArrayC n) (S : Kset) := ∏ e, coeff p S e
def positive (p : ArrayC n) := ∀ e,0 ≤ (p e).1 ∧ 0 ≤ (p e).2
def works (p : ArrayC n) (S : Kset) := ∀ e,coeff p S e ≠ 0

theorem expand (p : ArrayC n) (x : Config (Node n)) :
    factor read p x = ∑ S : Kset,mono read S x * weight p S := by
  rw [factor]
  simp only [Fold160.val,add_comm (p _).1,mul_comm (p _).2]
  rw [prod_add,powerset_univ]
  apply sum_congr rfl
  intro S _
  rw [prod_mul_distrib,mono,weight,mul_assoc]
  congr 1
  rw [←prod_sdiff (subset_univ S) (f:=coeff p S),mul_comm]
  refine congrArg₂ (· * ·) ?_ ?_
  · exact prod_congr rfl (fun i hi => by rw [coeff,if_neg (mem_sdiff.mp hi).2])
  · exact prod_congr rfl (fun i hi => by rw [coeff,if_pos hi])

theorem character_sum (p : ArrayC n) :
    Z p = (2:ℝ)^Fintype.card (Node n) *
      ∑ S ∈ closed (univ : Kset),weight p S := by
  rw [Z]
  simp only [expand]
  rw [sum_comm,mul_sum,closed,powerset_univ,sum_filter]
  apply sum_congr rfl
  intro S _
  rw [←sum_mul,orthogonal read read_lin]
  split <;> simp

theorem nonneg {p : ArrayC n} (h : positive p) (S : Kset) : 0 ≤ weight p S := by
  apply prod_nonneg
  intro e _
  rw [coeff]
  split
  · exact (h e).2
  · exact (h e).1

theorem detects {p : ArrayC n} (h : positive p) (S : Kset) : 0 < weight p S ↔ works p S := by
  rw [lt_iff_le_and_ne,and_iff_right (nonneg h S),ne_comm,weight,prod_ne_zero_iff]
  simp [works]

theorem strict {p : ArrayC n} (h : positive p) :
    0 < Z p ↔ ∃ S : Kset,even read S ∧ works p S := by
  rw [character_sum,mul_pos_iff_of_pos_left (by positivity),closed,powerset_univ]
  constructor
  · intro q
    by_contra g
    push_neg at g
    apply q.ne'
    apply sum_eq_zero
    intro S m
    exact le_antisymm (not_lt.mp (fun k => g S (mem_filter.mp m).2 ((detects h S).mp k))) (nonneg h S)
  · rintro ⟨S,i,j⟩
    exact sum_pos' (fun T _ => nonneg h T)
      ⟨S,mem_filter.mpr ⟨mem_univ _,i⟩,(detects h S).mpr j⟩

#print axioms character_sum
#print axioms strict
end Fold162
