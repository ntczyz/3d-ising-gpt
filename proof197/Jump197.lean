import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace Jump197
open Finset
open scoped BigOperators
noncomputable section

def w (a : ℝ) (n : ℕ) := a/(1+a)^(n+1)
def tail (a : ℝ) (N : ℕ) := 1/(1+a)^(N+1)

theorem diff (a : ℝ) (h : 0<a) (N : ℕ) :
    w a (N+1)=tail a N-tail a (N+1) := by
  unfold tail w
  rw [pow_succ _ (N+1)]
  field_simp

theorem telescope (a : ℝ) (h : 0<a) (N k : ℕ) :
    (∑ j ∈ range k,w a (N+j+1))=tail a N-tail a (N+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,diff a h,←Nat.add_assoc]
    ring

theorem geom_tail (a : ℝ) (h : 0<a) (N k : ℕ) :
    (∑ j ∈ range k,w a (N+j+1))≤tail a N := by
  rw [telescope a h]
  apply sub_le_self
  unfold tail
  positivity

theorem jump (u p M : ℝ) (hu : 16≤u) (hp : 0<p) (small : p≤4) (hm : 0≤M) :
    (M/p)*((2*p/u)^3/(1-(2*p/u)^2)) ≤ 192*M/u^3 := by
  have pos : 0<u := by linarith
  have r : 0<2*p/u := by positivity
  have b : 2*p/u≤1/2 := by rw [div_le_iff pos]; linarith
  have c : (3:ℝ)/4≤1-(2*p/u)^2 := by nlinarith
  apply le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (pow_nonneg r.le 3) (by norm_num) c) (by positivity))
  rw [show (M/p)*((2*p/u)^3/(3/4))=(32/3*p^2)*M/u^3 by field_simp; ring]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by nlinarith : 32/3*p^2 ≤192) hm) (by positivity)

#print axioms diff
#print axioms telescope
#print axioms geom_tail
#print axioms jump
end
end Jump197
