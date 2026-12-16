import Core192
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith

namespace Partition201
open Finset
open scoped BigOperators
noncomputable section

open Core192 (occ)
/- I indexes the unordered target pairs. The pattern identifies the
restricted FK partition, including isolated target sites. -/
variable {I : Type*} [Fintype I]

theorem event_gap (f : (I → Bool) → ℝ) (hf : ∀ x,0≤f x ∧ f x≤1)
    (x y : I → Bool) (le : ∀ i,x i=true → y i=true) :
    |f y-f x| ≤ ∑ i, (occ (y i)-occ (x i)) := by
  classical
  by_cases h : x=y
  · subst y; simp
  have hn : ∃ i,x i≠y i := by
    by_contra q
    push_neg at q
    exact h (funext q)
  obtain ⟨j,hj⟩ := hn
  have h₁ (i : I) : 0≤occ (y i)-occ (x i) := by
    cases a : x i
    · cases y i <;> simp [occ]
    · simp [le i a]
  have h₂ : occ (y j)-occ (x j)=1 := by
    cases a : x j <;> cases b : y j <;> simp_all [occ]
  have h₃ := single_le_sum (f:=fun i => occ (y i)-occ (x i)) (s:=univ)
      (fun i _ => h₁ i) (mem_univ j)
  dsimp only at h₃
  rw [h₂] at h₃
  refine le_trans ?_ h₃
  rw [abs_le]
  constructor <;> linarith [(hf x).1,(hf x).2,(hf y).1,(hf y).2]

theorem coupled {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp : ∀ j,0≤p j)
    (X Y : Ω → I → Bool) (le : ∀ j i,X j i=true → Y j i=true)
    (f : (I → Bool) → ℝ) (hf : ∀ x,0≤f x ∧ f x≤1)
    (B : ℝ)
    (h : ∀ i,(∑ j,p j*occ (Y j i))-(∑ j,p j*occ (X j i))≤B) :
    |(∑ j,p j*f (Y j))-(∑ j,p j*f (X j))|≤Fintype.card I*B := by
  rw [←sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ j,p j*(∑ i,(occ (Y j i)-occ (X j i))) := by
      apply sum_le_sum
      intro j _
      rw [←mul_sub,abs_mul,abs_of_nonneg (hp j)]
      exact mul_le_mul_of_nonneg_left (event_gap f hf _ _ (le j)) (hp j)
    _ = ∑ i,((∑ j,p j*occ (Y j i))-(∑ j,p j*occ (X j i))) := by
      simp only [mul_sum,mul_sub,←sum_sub_distrib]
      rw [sum_comm]
    _ ≤ ∑ _i : I,B := sum_le_sum fun i _ => h i
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

#print axioms event_gap
#print axioms coupled
end
end Partition201
