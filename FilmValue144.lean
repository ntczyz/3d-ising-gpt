import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FilmValue144

open scoped BigOperators

/-- The normalised single Ising bond, diagonal 1+t and off diagonal 1-t,
    has a positive quadratic form for t>0. -/
theorem bondForm (t x y : ℝ) :
    x*((1+t)*x+(1-t)*y)+y*((1-t)*x+(1+t)*y)
      = (x+y)^2+t*(x-y)^2 := by ring

theorem bondPositive (t x y : ℝ) (ht : 0 < t) (hn : (x,y) ≠ (0,0)) :
    0 < x*((1+t)*x+(1-t)*y)+y*((1-t)*x+(1+t)*y) := by
  rw [bondForm]
  by_cases h : x-y=0
  · have hs : x+y ≠ 0 := by
      intro hsum
      apply hn
      exact Prod.ext (show x = 0 by linarith) (show y = 0 by linarith)
    rw [h]
    simpa using sq_pos_of_ne_zero hs
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos ht (sq_pos_of_ne_zero h))

/-- For every circumference, including odd ones, an individual positive
    eigenvalue contributes at most the whole periodic trace. -/
theorem eigenPowerLePeriodicTrace {ι : Type*} [Fintype ι] (μ : ι → ℝ)
    (h : ∀ j, 0 ≤ μ j) (j : ι) (n : ℕ) :
    (μ j)^n ≤ ∑ i, (μ i)^n := by
  classical
  exact Finset.single_le_sum (fun i _ => pow_nonneg (h i) n) (Finset.mem_univ j)

#print axioms bondForm
#print axioms bondPositive
#print axioms eigenPowerLePeriodicTrace

end FilmValue144
