import LogKernel197
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp

namespace Mass197
open LogKernel197 Finset
open scoped BigOperators
noncomputable section

def flux (n k : ℕ) := ((k:ℝ)+1)*wt n k-(k:ℝ)*wt n (k+1)

theorem identity (n k : ℕ) :
    32*((n:ℝ)+1)*wt (n+1) (k+1) =
    32*(n:ℝ)*wt n (k+1)+(flux n k-flux n (k+1)) := by
  have p : (32:ℝ)*(n+1)≠0 := by positivity
  rw [wt,mul_div_cancel₀ _ p,flux,flux,Nat.cast_succ]
  ring

theorem update (n : ℕ) :
    32*((n:ℝ)+1)*(∑ k ∈ range (n+1),wt (n+1) (k+1)) =
    32*(n:ℝ)*(∑ k ∈ range n,wt n (k+1))+wt n 0 := by
  rw [mul_sum]
  simp only [identity,sum_add_distrib,←mul_sum,sum_range_sub' (flux n)]
  rw [sum_range_succ,flux,flux,triangle n (n+1) (by omega),triangle n (n+1+1) (by omega)]
  ring

theorem mass (n : ℕ) : 32*((n:ℝ)+1)*(∑ k ∈ range (n+1),wt (n+1) (k+1))=1 := by
  induction n with
  | zero => rw [update];simp [wt]
  | succ n ih =>
    rw [update,wt,Nat.cast_succ,ih,add_zero]

#print axioms identity
#print axioms update
#print axioms mass
end
end Mass197
