import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The sign-adjusted coefficients of the density and the bond belong
to the span of binomial polynomials. No truncation in the field order k. -/
namespace Axis192
open Finset
open scoped BigOperators
noncomputable section

def basis (j k : ℕ) := (-1:ℝ)^(k+j)*(k.choose j : ℝ)
def window (r : ℕ) (f : ℕ → ℝ) (k : ℕ) :=
  ∑ i ∈ range (r+1), (r.choose i:ℝ)*f (k+i)
def jet (d : ℕ) (a : ℕ → ℝ) (k : ℕ) :=
  ∑ j ∈ range (d+1), a j*basis j k

theorem step (f : ℕ → ℝ) (r k : ℕ) :
    window (r+1) f k=window r f (k+1)+window r f k := by
  have u : (∑ i ∈ range (r+1), (r.choose (i+1):ℝ)*f (k+(i+1)))+
      f k = window r f k := by
    have e := sum_range_succ' (fun i => (r.choose i:ℝ)*f (k+i)) (r+1)
    rw [sum_range_succ] at e
    simpa [window] using e.symm
  rw [window, sum_range_succ',←u,window]
  simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib,
    Nat.choose_zero_right,Nat.cast_one,one_mul,add_zero]
  have v (i : ℕ) : k+1+i=k+(i+1) := by omega
  simp only [v, add_assoc]

theorem first (j k : ℕ) :
    basis (j+1) (k+1)+basis (j+1) k=basis j k := by
  rw [basis,basis,basis,show k+1+(j+1)=k+j+2 by omega,show k+(j+1)=k+j+1 by omega,
      pow_add,pow_succ,Nat.choose_succ_succ,Nat.cast_add]
  ring

theorem zero (k : ℕ) : basis 0 (k+1)+basis 0 k=0 := by
  simp [basis,pow_succ]

theorem step_input (f : ℕ → ℝ) (r k : ℕ) :
    window (r+1) f k=window r (fun i => f (i+1)+f i) k := by
  rw [step,window,window,window]
  simp only [mul_add,sum_add_distrib]
  have v (i : ℕ) : k+1+i=k+i+1 := by omega
  simp only [v]

theorem annihilate (j r : ℕ) (h : j<r) (k : ℕ) :
    window r (basis j) k=0 := by
  induction j generalizing r with
  | zero =>
    cases r with
    | zero => omega
    | succ r => rw [step_input]; simp [window,zero]
  | succ j ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [step_input]
      simp only [first]
      exact ih r (by omega)

theorem annihilate_jet (a : ℕ → ℝ) (d r : ℕ) (h : d<r) (k : ℕ) :
    window r (jet d a) k=0 := by
  simp only [window,jet,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j hj
  have e := annihilate j r (by have g := mem_range.mp hj; omega) k
  rw [window] at e
  calc
    _ = a j*(∑ i ∈ range (r+1),(r.choose i:ℝ)*basis j (k+i)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [e,mul_zero]

theorem recurrence (f : ℕ → ℝ) (a : ℕ → ℝ) (d : ℕ) (h : ∀ k, f k=jet d a k)
    (k : ℕ) :
    f (k+(d+1))= -∑ i ∈ range (d+1), ((d+1).choose i : ℝ)*f (k+i) := by
  have u := annihilate_jet a d (d+1) (Nat.lt_succ_self _) k
  have he : f=jet d a := funext h
  rw [←he,window,sum_range_succ,Nat.choose_self,Nat.cast_one,one_mul] at u
  linarith only [u]

theorem dim3 (f : ℕ → ℝ) : (∑ j ∈ range (3+1),(Nat.choose 3 j:ℝ)*f j)=
    f 0+3*f 1+3*f 2+f 3 := by
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero]
  norm_num [Nat.choose]

#print axioms step
#print axioms first
#print axioms annihilate
#print axioms annihilate_jet
#print axioms recurrence
#print axioms dim3
end
end Axis192
