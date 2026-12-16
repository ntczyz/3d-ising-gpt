import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Ring

/-! An axis contributes an ordered pair of opposite directions.
Their interaction with earlier directions uses four counts for the
Ising application, with no coupling of the two new directions to each other. -/
namespace Rib190
open Finset
open scoped BigOperators
noncomputable section
variable {S : Type*} [Fintype S] [DecidableEq S]
def bump (c : S → ℕ) (a b i : S) :=
  c i + (if i=a then 1 else 0) + (if i=b then 1 else 0)

def hist : List (S × S) → S → ℕ
  | [] => fun _ => 0
  | (x,y)::l => bump (hist l) x y

def block (K : S → S → ℝ) (a b i : S) := K a i*K b i

def raw (K : S → S → ℝ) (a b : S) : List (S × S) → ℝ
  | [] => 1
  | (x,y)::l => raw K a b l * block K a b x * block K a b y

def fold (K : S → S → ℝ) (a b : S) (c : S → ℕ) :=
  ∏ i, block K a b i ^ c i

theorem counts (l : List (S × S)) :
    (∑ i, hist l i)=2*l.length := by
  induction l with
  | nil => simp [hist]
  | cons u l h =>
    rcases u with ⟨a,b⟩
    simp only [hist,bump,sum_add_distrib,h]
    simp
    omega

theorem factor (K : S → S → ℝ) (a b : S) (l : List (S × S)) :
    raw K a b l=fold K a b (hist l) := by
  induction l with
  | nil => simp [raw,fold,hist]
  | cons u l h =>
    rcases u with ⟨x,y⟩
    have point (v : S) :
        (∏ i, block K a b i ^ (if i=v then 1 else 0 : ℕ)) = block K a b v := by
      rw [prod_eq_single v]
      · simp
      · intro j _ e
        simp [e]
      · simp
    rw [raw,h,hist]
    simp only [fold,bump,pow_add,prod_mul_distrib,point]

variable (K : S → S → ℝ) (H : S → ℝ) (Z : (S → ℕ) → ℝ)

def full (K : S → S → ℝ) (H : S → ℝ) (Z : (S → ℕ) → ℝ) :
    ℕ → List (S × S) → ℝ
  | 0,l => Z (hist l)
  | n+1,l => ∑ a, ∑ b, H a*H b*raw K a b l * full K H Z n ((a,b)::l)

def countRec (K : S → S → ℝ) (H : S → ℝ) (Z : (S → ℕ) → ℝ) :
    ℕ → (S → ℕ) → ℝ
  | 0,c => Z c
  | n+1,c => ∑ a, ∑ b, H a*H b*fold K a b c * countRec K H Z n (bump c a b)

theorem exact (n : ℕ) (l : List (S × S)) :
    full K H Z n l=countRec K H Z n (hist l) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [full,countRec]
    refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
    rw [factor,ih,hist]

theorem insensitive (n : ℕ) (l r : List (S × S)) (h : hist l=hist r) :
    full K H Z n l = full K H Z n r := by
  rw [exact,exact,h]

#print axioms counts
#print axioms factor
#print axioms exact
#print axioms insensitive
end
end Rib190
