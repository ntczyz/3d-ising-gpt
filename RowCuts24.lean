import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RowCuts24
-- Coordinates u=x+y, v=x-y. Each of the two potential edges between
-- u and u+1 over the elementary v interval [k,k+1] has one valid parity.
theorem unique_edge (u k : ℤ) :
    ((u+k)%2=0 ∧ (u+(k+1))%2≠0) ∨
    ((u+k)%2≠0 ∧ (u+(k+1))%2=0) := by omega

theorem diamond (x y r : ℤ) :
    (|x|+|y| ≤ r) ↔
      (-r ≤ x+y ∧ x+y ≤ r ∧ -r ≤ x-y ∧ x-y ≤ r) := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy <;>
    simp [abs_of_nonneg, abs_of_nonpos, hx, hy] <;> omega

theorem widths (R : ℕ) :
    ((2*R : ℕ) : ℤ) = (R:ℤ) - (-(R:ℤ)) := by push_cast; ring

theorem log_budget (x : ℝ) (hx : 0≤x) (m w : ℕ) :
    (m:ℝ)*Real.log (1+x^w) ≤ (m:ℝ)*x^w := by
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
  have h := Real.log_le_sub_one_of_pos (show 0<1+x^w by positivity)
  linarith

theorem corrected (q b v x : ℝ) (hv : 0<v) (hx : 0≤x) (m w : ℕ)
    (h : v*(b-q) ≤ (m:ℝ)*Real.log (1+x^w)) :
    b-q ≤ (m:ℝ)*x^w/v := by
  apply (le_div_iff hv).2
  rw [mul_comm]
  exact h.trans (log_budget x hx m w)
-- All cut edges are disjoint when adjacent labels differ by at most one.
theorem width_ceiling (R : ℕ) (hR : 0<R) (width : Fin (2*R) → ℕ)
    (budget : ∑ i, width i ≤ 4*R^2) : ∃ i, width i ≤ 2*R := by
  by_contra h
  push_neg at h
  have low : ∑ i : Fin (2*R), (2*R+1) ≤ ∑ i, width i :=
    Finset.sum_le_sum (fun i _ => h i)
  simp at low
  nlinarith
end RowCuts24

