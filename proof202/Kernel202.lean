import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Kernel202
open Finset
open scoped BigOperators
noncomputable section

def weight (k n : ℝ) := (n-k)*(n+1-k)/(k*n*(n+1))
def mass (n : ℝ) := (1/n+1/(n+1))/2
def rate (n : ℝ) := 1/(n^2-1)

theorem cascade (k n : ℝ) (hk : 1≤k) (hn : k≤n) :
    weight k (n+1) - weight k n = 2*(1-k/(n+1))*rate (n+1) := by
  have q : 0<n := by linarith
  have a : 0<(n+1)^2-1 := by nlinarith
  unfold weight rate
  field_simp
  ring

theorem kernel (k : ℝ) (hk : 1≤k) (m : ℕ) :
    (∑ j ∈ range m,2*(1-k/(k+j+1))*rate (k+j+1)) = weight k (k+m) := by
  induction m with
  | zero => simp [weight]
  | succ m ih =>
    rw [sum_range_succ,ih,Nat.cast_succ,←add_assoc k (m:ℝ) 1]
    have h := cascade k (k+m) hk (by linarith [Nat.cast_nonneg (α:=ℝ) m])
    linarith only [h]

theorem fall (n : ℝ) (hn : 1≤n) : mass n - mass (n+1)=rate (n+1) := by
  have a : 0<(n+1)^2-1 := by nlinarith
  unfold mass rate
  field_simp
  ring

theorem tail (n : ℝ) (hn : 1≤n) (m : ℕ) :
    (∑ j ∈ range m,rate (n+j+1))=mass n-mass (n+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,Nat.cast_succ,←add_assoc n (m:ℝ) 1]
    have h := fall (n+m) (by linarith [Nat.cast_nonneg (α:=ℝ) m])
    linarith only [h]

theorem mass_bound (n : ℝ) (hn : 1≤n) : 0≤mass n ∧ mass n≤1/n := by
  have p : 0<n := by linarith
  unfold mass
  exact ⟨by positivity,by linarith [one_div_le_one_div_of_le p (by linarith : n≤n+1)]⟩

#print axioms cascade
#print axioms kernel
#print axioms fall
#print axioms tail
#print axioms mass_bound
end
end Kernel202
