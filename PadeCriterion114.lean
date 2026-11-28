import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.Ring

namespace PadeCriterion114
open Polynomial

-- The cross-product identity follows by matching enough Taylor coefficients.
-- Explicit Bezout witnesses force every competing denominator to contain q.
theorem denom_dvd {F : Type*} [Field F] (p q u v a b : F[X])
    (coprime : u*p+v*q=1) (crossEq : p*b=q*a) : q ∣ b := by
  refine ⟨u*a+v*b, ?_⟩
  calc
    b = (u*p+v*q)*b := by rw [coprime,one_mul]
    _ = u*(p*b)+v*q*b := by ring
    _ = q*(u*a+v*b) := by rw [crossEq]; ring

theorem degree_lower {F : Type*} [Field F] (p q u v a b : F[X])
    (coprime : u*p+v*q=1) (crossEq : p*b=q*a) (nz : b ≠ 0) :
    q.natDegree ≤ b.natDegree := natDegree_le_of_dvd (denom_dvd p q u v a b coprime crossEq) nz

end PadeCriterion114

