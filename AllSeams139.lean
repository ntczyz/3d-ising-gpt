import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace AllSeams139

/-- Sum the isolated-plane coefficient, the full two-bond correction, and
    the minimum four-bond terms over every allowed shape of seam profile. -/
theorem full_quartic {R : Type*} [Field R] (u : R) (h : 1-u ≠ 0) :
    1 + u*(18+14*u+8*u^2)/(1-u)^3 -
        5*((u/(1-u)^2)^2-(u^2/(1-u)^2)^2) =
        (1+15*u+12*u^2+2*u^3)/(1-u)^3 := by
  field_simp
  ring

/-- Clearing the generating-function denominator amounts to the third
    difference of these coefficients for positive vertical half-degree. -/
theorem coeff_tail {R : Type*} [CommRing R] (n : R) :
    (15*(n+3)^2+3) - 3*(15*(n+2)^2+3) +
    3*(15*(n+1)^2+3) - (15*n^2+3) = 0 := by ring

theorem starts :
    let a := fun j : ℕ => if j=0 then (1:ℤ) else 15*(j:ℤ)^2+3
    a 0=1 ∧ a 1-3*a 0=15 ∧ a 2-3*a 1+3*a 0=12 ∧
      a 3-3*a 2+3*a 1-a 0=2 := by decide

/-- Summing the optional left and right plateaus cancels both spurious
    poles at -1 from the two four-bond plateaus of a valley. -/
theorem valley_poles_cancel {R : Type*} [Field R] (u : R)
    (h : 1-u ≠ 0) (h2 : 1-u^2 ≠ 0) :
    88*(u^2/(1-u^2))^2*(u/(1-u))*(1+2*(u/(1-u)))^2 =
      88*u^5/(1-u)^5 := by
  field_simp
  ring

#print axioms full_quartic
#print axioms coeff_tail
#print axioms starts
#print axioms valley_poles_cancel
end AllSeams139
