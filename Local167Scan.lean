import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Abel
open Finset
open scoped BigOperators
namespace Local167
abbrev B := ZMod 2
abbrev Line := ℕ → B
def D (n : ℕ) (f : Line) (i : ℕ) := f (if i+1<n then i+1 else 0)-f i
def P (f : Line) (i : ℕ) := ∑ j ∈ range i, f j
def Q (n : ℕ) (f : Line) (i : ℕ) := ∑ j ∈ range n, if i<j then f j else 0
def J (n : ℕ) (f : Line) (i : ℕ) := if i+1=n then P f n else 0
def pairing (n : ℕ) (f g : Line) := ∑ i ∈ range n, f i * g i

theorem origin (n : ℕ) (f : Line) {i : ℕ} (h : i<n) :
    P (D n f) i=f i-f 0 := by
  induction i with
  | zero => simp [P]
  | succ i ih =>
    change P (D n f) (i+1)=_
    rw [P,sum_range_succ,←P,ih (by omega),D,if_pos h]
    abel

theorem terminal (n : ℕ) (f : Line) {i : ℕ} (h : i<n) :
    D n (P f) i=f i-J n f i := by
  by_cases v : i+1=n
  · rw [D,if_neg (by omega),J,if_pos v,←v,P,P,P,sum_range_succ]
    simp
  rw [D,if_pos (by omega),J,if_neg v,P,P,sum_range_succ]
  abel

theorem cyclic (n : ℕ) (f : Line) {i : ℕ} (h : i<n) :
    D n (P (D n f)) i=D n f i := by
  have c : (if i+1<n then i+1 else 0)<n := by split <;> omega
  rw [D,origin n f c,origin n f h,D]
  abel

theorem causal (n : ℕ) (f : Line) {i : ℕ} (h : i<n) :
    P (D n (P f)) i=P f i := by
  rw [origin _ _ h]
  simp [P]

theorem adjoint (n : ℕ) (f g : Line) :
    pairing n (P f) g = pairing n f (Q n g) := by
  have z (i : ℕ) (h : i∈range n) : P f i = ∑ j ∈ range n,if j<i then f j else 0 := by
    rw [←sum_filter,P]
    have w : (range n).filter (fun j => j<i)=range i := by
      ext j; simp only [mem_filter,mem_range]
      have e := mem_range.mp h
      omega
    rw [w]
  unfold pairing
  calc
    _ = ∑ i ∈ range n,∑ j ∈ range n,(if j<i then f j else 0)*g i := by
      apply sum_congr rfl
      intro i h
      rw [z i h,sum_mul]
    _ = _ := by
      rw [sum_comm]
      simp only [Q,mul_sum,ite_mul,mul_ite,zero_mul,mul_zero]
#print axioms origin
#print axioms terminal
#print axioms cyclic
#print axioms causal
#print axioms adjoint
end Local167
