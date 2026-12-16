import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.ZMod.Basic
/-! Integer weights on energy shells, and finite scalar consequences of
a supplied ATG inequality. The ATG spectral theorem is not postulated here. -/
namespace Shell193
open Finset
open scoped BigOperators
noncomputable section

theorem tri (a b c : ℝ) :
    (a*b+a*c+a*b*c)+(a*b+b*c+a*b*c)+(a*c+b*c+a*b*c) =
      2*(a*b+a*c+b*c)+3*(a*b*c) := by ring

theorem count (a b c : ℕ) :
    (a+1)*(b+1)*(c+1) = 1+a+b+c+a*b+a*c+b*c+a*b*c := by ring

theorem odd (a b : ℤ) (ha : (a : ZMod 2)=1) (hb : (b : ZMod 2)=1) (r s : ℕ) :
    ((a^r*b^s:ℤ): ZMod 2)=1 := by simp [ha,hb]

variable {Ω : Type*} (s : Finset Ω) (d : Ω → ℕ)
def N (k : ℕ) := (s.filter (fun i => d i=k)).card

theorem regroup (M : ℕ) (h : ∀ i ∈ s, d i ≤ M) (f : ℕ → ℝ) :
    (∑ i ∈ s, f (d i))=∑ k ∈ range (M+1),(N s d k:ℝ)*f k := by
  have eq (k : ℕ) : (N s d k:ℝ)*f k=∑ i∈s, if d i=k then f k else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,N]
  simp_rw [eq]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  have mem : d i ∈ range (M+1) := mem_range.mpr (Nat.lt_succ_of_le (h i hi))
  simp [mem]

theorem peak (M : ℕ) (h : ∀ i ∈ s, d i ≤ M) (q : ℝ) (hq : 0≤q)
    (k : ℕ) (hk : k≤M) (mx : ∀ j ≤ M,(N s d j:ℝ)*q^j ≤ N s d k*q^k) :
    (N s d k:ℝ)*q^k ≤ ∑ i∈s,q^(d i) ∧
    (∑ i∈s,q^(d i))≤(M+1:ℝ)*(N s d k*q^k) := by
  rw [regroup s d M h (fun i => q^i)]
  constructor
  · exact single_le_sum (f:=fun j => (N s d j : ℝ)*q^j) (fun j _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hk))
  · have v := sum_le_sum (s:=range (M+1)) (fun i hi => mx i
      (Nat.le_of_lt_succ (mem_range.mp hi)))
    simpa [sum_const,nsmul_eq_mul] using v

theorem mark (M : ℕ) (h : ∀ i∈s,d i≤M) (q : ℝ) :
    (∑ i∈s,(d i : ℝ)*q^(d i))=
      ∑ k∈range (M+1),(N s d k:ℝ)*((k:ℝ)*q^k) :=
  regroup s d M h (fun k => (k:ℝ)*q^k)

theorem two_error (logN P α β E W logR ent : ℝ)
    (atg : (1-α-β)*(3/2*logN-P) ≤
      (α+β)*(E*logN)+3/2*ent)
    (wire : P ≤ W+3/2*logR) (h : α+β<1) :
    (1-α-β)*(3/2*logN-W-3/2*logR) ≤
      (α+β)*(E*logN)+3/2*ent := by
  have t : 0≤1-α-β := by linarith
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith) t) atg

#print axioms tri
#print axioms count
#print axioms odd
#print axioms regroup
#print axioms peak
#print axioms mark
#print axioms two_error
end
end Shell193
