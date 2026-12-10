import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace BondJets141

/-- The nonempty source component of the monomial-indexed eigenvector
    equation. At zero longitudinal coupling the same normalization works. -/
theorem source_step {R : Type*} [Field R] (w lower feedback : R)
    (h : 1-w ≠ 0) (a : R) :
    a + feedback = w*(a+lower) ↔ a=(w*lower-feedback)/(1-w) := by
  rw [eq_div_iff h]
  constructor
  · intro H
    calc
      a*(1-w) = a+feedback-w*a-feedback := by ring
      _ = w*lower-feedback := by rw [H]; ring
  · intro H
    calc
      a+feedback = a*w + (a*(1-w)+feedback) := by ring
      _ = w*(a+lower) := by rw [H]; ring

/-- The graph recurrence receives three independently grouped families:
    tree supports, one-cycle supports and two-cycle supports. -/
theorem orders_eight_ten :
    (-(1:ℚ)/8-1/4+3/8=0) ∧
    (-(65:ℚ)/128+473/128-137/256=679/256) := by norm_num

theorem tenth_axes (X Y : ℚ) :
    (67/512)*(X^2*Y^8+X^8*Y^2)+(153/128)*(X^4*Y^6+X^6*Y^4) =
    X^2*Y^2*(X^2+Y^2)*(67*(X^2-Y^2)^2+679*X^2*Y^2)/512 := by ring

#print axioms source_step
#print axioms orders_eight_ten
#print axioms tenth_axes
end BondJets141
