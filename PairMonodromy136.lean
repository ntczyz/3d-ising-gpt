import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace PairMonodromy136
open PowerSeries
open scoped BigOperators
noncomputable section

/-- A linear combination of reciprocals of distinct shifts, after clearing
    denominators, has independent simple residues. -/
theorem separate_shifts {F I : Type*} [Field F] [Fintype I] [DecidableEq I]
    (a w : I → F) (injective : Function.Injective a)
    (h : ∀ x : F, ∑ i, w i * ∏ j ∈ Finset.univ.erase i, (x-a j) = 0) :
    ∀ i, w i=0 := by
  intro i
  have hi := h (a i)
  rw [Finset.sum_eq_single i] at hi
  · apply (mul_eq_zero.mp hi).resolve_right
    exact Finset.prod_ne_zero_iff.mpr (fun j hj =>
      sub_ne_zero.mpr fun he => (Finset.ne_of_mem_erase hj) (injective he).symm)
  · intro j _ hji
    have hmem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ _⟩
    have zero : (∏ k ∈ Finset.univ.erase j, (a i-a k))=0 := by
      apply Finset.prod_eq_zero hmem
      exact sub_self _
    rw [zero,mul_zero]
  · simp

variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_deriv (f : R →+* S) (g : PowerSeries R) :
    PowerSeries.map f (derivative R g)=derivative S (PowerSeries.map f g) := by
  ext n
  simp [coeff_map,coeff_derivative]

def jet (R : Type*) [CommRing R] (g : PowerSeries R) : ℕ → PowerSeries R
  | 0 => g
  | k+1 => derivative R (jet R g k)

theorem map_jet (f : R →+* S) (g : PowerSeries R) (n : ℕ) :
    PowerSeries.map f (jet R g n)=jet S (PowerSeries.map f g) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [jet,map_deriv,ih]

/-- Use f=constantCoeff to specialize a normalized operator at t=0.
    The operator coefficients in the application are polynomials in z. -/
theorem specialize_ode (f : R →+* S) (g : PowerSeries R)
    (d : ℕ) (P : Fin (d+1) → PowerSeries R)
    (h : ∑ i, P i * jet R g i.val=0) :
    ∑ i, PowerSeries.map f (P i) * jet S (PowerSeries.map f g) i.val=0 := by
  have h' := congrArg (PowerSeries.map f) h
  simpa only [map_sum,map_mul,map_jet,map_zero] using h'

/-- Scalar first-return / bulk-resolvent identity after matching the 4
    neighbour weights and the 1/2 for oriented relative coordinates. -/
theorem first_return {A : Type*} [CommRing A] (walk punctured z : A)
    (eqn : walk * (1-8*z^2*punctured)=1) :
    8*z^2*walk*punctured = walk-1 := by
  linear_combination -eqn

#print axioms separate_shifts
#print axioms map_deriv
#print axioms map_jet
#print axioms specialize_ode
#print axioms first_return

/-- Clearing powers of G from its second-order Picard–Fuchs equation
    yields a nonlinear differential equation for the reciprocal W. -/
theorem reciprocal_pf {F : Type*} [Field F] (s w a b : F) (hw : w ≠ 0)
    (pf : (1-s)*(2*a^2-w*b)/w^3 + 2*s*a/w^2-s/w=0) :
    (1-s)*(2*a^2-w*b)+2*s*w*a-s*w^2=0 := by
  field_simp [hw] at pf
  have eqn : ((1-s)*(2*a^2-w*b)+2*s*w*a-s*w^2)*w^3=0 := by
    linear_combination pf
  exact (mul_eq_zero.mp eqn).resolve_right (pow_ne_zero _ hw)
#print axioms reciprocal_pf
end
end PairMonodromy136
