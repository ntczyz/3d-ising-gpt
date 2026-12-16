import Cut198
import Mathlib.Algebra.BigOperators.Intervals

namespace Ferro198
open Finset
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def CanCut (w : Weight V) (t : ℝ) (b : V → ℕ) :=
  ∃ d, Ferro d ∧ w = bond d t b

def price {α : Type*} (t : ℝ) (v : α → ℝ) : List α → ℝ
  | [] => 0
  | b::L => v b+t⁻¹*price t v L

theorem price_add {α : Type*} (t : ℝ) (u v : α → ℝ) (L : List α) :
    price t (fun b => u b+v b) L = price t u L+price t v L := by
  induction L with
  | nil => simp [price]
  | cons b L ih => rw [price,ih,price,price];ring

theorem price_scale {α : Type*} (t c : ℝ) (u : α → ℝ) (L : List α) :
    price t (fun b => c*u b) L = c*price t u L := by
  induction L with
  | nil => simp [price]
  | cons b L ih => rw [price,ih,price];ring

theorem mixed {α : Type*} (L : List α) (v : α → ℝ) (t a : ℝ)
    (hv : ∀ b ∈ L, v b = a) :
    price t v L = (∑ i ∈ range L.length,(t⁻¹)^i)*a := by
  induction L with
  | nil => simp [price]
  | cons b L ih =>
    rw [price,hv b (by simp),ih (fun c hc => hv c (by simp [hc])),List.length_cons,
      sum_range_succ']
    simp only [pow_zero,pow_succ',←mul_sum]
    ring

variable {t : ℝ} {w : Weight V}

theorem path (ht : 0<t) (lt : t<1) (hw : Ferro w) (p : V → ℕ)
    (L : List (V → ℕ)) (hd : ∀ b ∈ L, CanCut w t b) :
    cov w p L.sum ≤ price t (cov w p) L := by
  induction L with
  | nil =>
    have h : mean w 0=1 := div_self (zpos hw).ne'
    simp [price,cov,h]
  | cons b L ih =>
    obtain ⟨d,hD,eq⟩ := hd b (by simp)
    rw [List.sum_cons,add_comm b,price]
    exact (cut ht lt hD eq p L.sum).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (ih fun c hc => hd c (by simp [hc])) (inv_nonneg.mpr ht.le)) _)

#print axioms path
#print axioms mixed
#print axioms price_add
#print axioms price_scale
end
end Ferro198
