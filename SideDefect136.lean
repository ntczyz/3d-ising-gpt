import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace SideDefect136
open PowerSeries
open scoped BigOperators
noncomputable section
variable {R : Type*} [CommRing R]

/-- The other marked interfaces can themselves be formal variables in R. -/
theorem first_product (f g : PowerSeries R) :
    coeff R 1 (f*g) = coeff R 0 f * coeff R 1 g + coeff R 1 f * coeff R 0 g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

/-- Z=marginal denominator, N its numerator. The first derivative is a covariance. -/
theorem boundary_response {I : Type*} [Fintype I]
    (Z N f : PowerSeries R) (c : R) (source ordinary right : I → R)
    (eqn : Z*f=N) (one : coeff R 0 Z=1) (base : coeff R 0 f=c)
    (z1 : coeff R 1 Z=∑ i, ordinary i*right i)
    (n1 : coeff R 1 N=∑ i, source i*right i) :
    coeff R 1 f=∑ i, (source i-c*ordinary i)*right i := by
  have h := congrArg (coeff R 1) eqn
  rw [first_product, one, base, z1, n1, one_mul] at h
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  rw [← h]
  ring

/-- At the central interface Z(0)=1. The formal logarithmic derivative
    gives twice the marked fourth-order connected coefficient. -/
theorem central_log (Z L : PowerSeries R)
    (h : Z*derivative R L=derivative R Z) (one : coeff R 0 Z=1) :
    2*coeff R 2 L = 2*coeff R 2 Z-(coeff R 1 Z)^2 := by
  have h0 := congrArg (coeff R 0) h
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h0
  simp [coeff_derivative,one] at h0
  have h1 := congrArg (coeff R 1) h
  rw [first_product,one,one_mul,coeff_derivative,coeff_derivative,coeff_derivative] at h1
  simp at h1
  rw [h0] at h1
  linear_combination h1

/-- Both normalized half-slabs share a common pair on the central seam.
    Squaring its sum gives the two freely indexed pairs, including repeated pairs. -/
theorem square_contraction {I : Type*} [Fintype I] (a b : I → R) :
    (∑ i, a i*b i)^2 = ∑ i, ∑ j, (a i*a j)*(b i*b j) := by
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

/-- In the two-ended Frobenius correction, each nonempty half-chain
    differentiates only one copy at the nearest marked interface. -/
theorem frobenius {I : Type*} [Fintype I] (c a b : I → R) :
    (∑ i, ∑ j, (a i*c j+c i*a j)*(b i*c j+c i*b j)) =
    2*((∑ i, c i*c i)*(∑ i, a i*b i) + (∑ i, a i*c i)*(∑ i, b i*c i)) := by
  have sep (f g : I → R) : (∑ i, ∑ j, f i*g j) = (∑ i, f i)*(∑ j, g j) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
  have expand (i j : I) :
      (a i*c j+c i*a j)*(b i*c j+c i*b j) =
      (a i*b i)*(c j*c j)+(a i*c i)*(b j*c j)+
      (b i*c i)*(a j*c j)+(c i*c i)*(a j*b j) := by ring
  simp_rw [expand, Finset.sum_add_distrib]
  rw [sep,sep,sep,sep]
  ring


/-- p and q are the two- and connected four-point functions on the labeled
    subset encoded by its six-bit mask (labels are numbered 0 through 5).
    u is the connected six-point function.
    Labels may occupy the same physical site. Expanding moments into zero-field
    cumulants leaves precisely eight products of a two- and a four-point function. -/
theorem connected_insertion (p q : ℕ → R) (u : R) :
    (u + p 3*q 60 + p 5*q 58 + p 9*q 54 + p 17*q 46 + p 33*q 30 + p 6*q 57 + p 10*q 53 + p 18*q 45 + p 34*q 29 + p 12*q 51 + p 20*q 43 + p 36*q 27 + p 24*q 39 + p 40*q 23 + p 48*q 15 + p 3*p 12*p 48 + p 3*p 20*p 40 + p 3*p 36*p 24 + p 5*p 10*p 48 + p 5*p 18*p 40 + p 5*p 34*p 24 + p 9*p 6*p 48 + p 9*p 18*p 36 + p 9*p 34*p 20 + p 17*p 6*p 40 + p 17*p 10*p 36 + p 17*p 34*p 12 + p 33*p 6*p 24 + p 33*p 10*p 20 + p 33*p 18*p 12) - (q 15 + p 3*p 12 + p 5*p 10 + p 9*p 6)*p 48
      - p 3*((q 60 + p 12*p 48 + p 20*p 40 + p 36*p 24)-p 12*p 48)
      - p 12*((q 51 + p 3*p 48 + p 17*p 34 + p 33*p 18)-p 3*p 48)
      - p 5*((q 58 + p 10*p 48 + p 18*p 40 + p 34*p 24)-p 10*p 48)
      - p 10*((q 53 + p 5*p 48 + p 17*p 36 + p 33*p 20)-p 5*p 48)
      - p 9*((q 54 + p 6*p 48 + p 18*p 36 + p 34*p 20)-p 6*p 48)
      - p 6*((q 57 + p 9*p 48 + p 17*p 40 + p 33*p 24)-p 9*p 48) =
      u + p 17*q 46 + p 33*q 30 + p 18*q 45 + p 34*q 29 + p 20*q 43 + p 36*q 27 + p 24*q 39 + p 40*q 23 := by ring

/-- For a fixed four-site set, the three same-pair products cancel individually. -/
theorem cancel_matching (a b c d e f v w : R) :
    (v+a+b+c)*(w+d+e+f) - a*d-b*e-c*f =
    v*w+v*(d+e+f)+(a+b+c)*w+a*(e+f)+b*(d+f)+c*(d+e) := by ring

#print axioms connected_insertion
#print axioms cancel_matching
#print axioms first_product
#print axioms boundary_response
#print axioms central_log
#print axioms square_contraction
#print axioms frobenius
end
end SideDefect136
