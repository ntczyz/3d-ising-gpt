import Contrast164
import Pauli149Sector
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Tile148 Finset Real
open scoped BigOperators
noncomputable section
namespace Contrast164
variable {k : ℕ} {J : Type*} [Fintype J]

def diff (f : Config (Fin k) → ℝ) := ∑ x, parity x * f x

def bit (i : Fin k) : Config (Fin k) := fun j => decide (j=i)

def misses (f : Config (Fin k) → ℝ) :=
  ∃ i : Fin k, ∀ a, f (Tile148.flip (bit i) a)=f a

theorem odd_bit (i : Fin k) : parity (bit i) = -1 := by
  rw [parity,prod_eq_single i]
  · simp [bit,spin]
  · intro j _ h
    simp [bit,h,spin]
  · simp

theorem cancels {f : Config (Fin k) → ℝ} (h : misses f) : diff f = 0 := by
  obtain ⟨i,p⟩ := h
  have e := Equiv.sum_comp (Equiv.ofBijective _ (show Function.Involutive (Tile148.flip (bit i))
      from flip_twice (bit i)).bijective) (fun a => parity a * f a)
  change (∑ a, parity (Tile148.flip (bit i) a) * f (Tile148.flip (bit i) a))=diff f at e
  simp only [p,Pauli149.parity_flip,odd_bit,neg_one_mul,neg_mul,one_mul,sum_neg_distrib] at e
  change -diff f = diff f at e
  linarith

theorem cancels_sum {F : J → Config (Fin k) → ℝ} (h : ∀ j, misses (F j)) :
    diff (fun a => ∑ j,F j a) = 0 := by
  simp only [diff,mul_sum]
  rw [sum_comm]
  exact sum_eq_zero (fun j _ => cancels (h j))

theorem top (K : ℝ) (k : ℕ) :
    diff (fun a => log (strip K k a)) = log (1+tanh (2*K)^(4*k+8)) := by
  rw [diff,sum_eq_single (fun _ => false)]
  · simp [strip_exact,parity,spin]
  · intro a _ h
    have t : ¬ ∀ i, a i=false := fun e => h (funext e)
    simp [strip_exact,t]
  · simp

theorem strict {K : ℝ} (h : K ≠ 0) (k : ℕ) :
    0 < log (1+tanh (2*K)^(4*k+8)) := by
  have nz : tanh (2*K) ≠ 0 := by
    rw [tanh_eq_sinh_div_cosh,sinh_eq]
    apply div_ne_zero _ (cosh_pos _).ne'
    apply div_ne_zero _ (by norm_num)
    intro z
    have p := Real.exp_injective (sub_eq_zero.mp z)
    exact h (by linarith)
  apply Real.log_pos
  rw [show 4*k+8=(2*k+4)*2 by omega,pow_mul]
  exact lt_add_of_pos_right _ (sq_pos_of_ne_zero (pow_ne_zero _ nz))

theorem no_closure {K : ℝ} (h : K ≠ 0)
    (F : J → Config (Fin k) → ℝ) (m : ∀ j, misses (F j)) :
    ¬ ∀ a, log (strip K k a) = ∑ j, F j a := by
  intro e
  have p := top K k
  simp_rw [e] at p
  rw [cancels_sum m] at p
  exact (strict h k).ne p

#print axioms cancels
#print axioms top
#print axioms strict
#print axioms no_closure
end Contrast164
