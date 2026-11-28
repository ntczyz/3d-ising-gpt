import Interference109
import Mathlib.Tactic.LinearCombination

namespace Reflection110

-- Conditional on the pinning, two identical independent sums multiply.
theorem fold {I : Type*} [Fintype I] {R : Type*} [CommSemiring R]
    (f : I → R) (w : R) :
    (∑ x, ∑ y, w*f x*f y) = w*(∑ x, f x)^2 := by
  simp only [sq,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

-- Equality of the two half-box polynomials doubles their root order.
theorem double_factor {R : Type*} [CommRing R] (p a unit : R) (n : ℕ)
    (h : p^n ∣ a) : p^(2*n) ∣ unit*a^2 := by
  obtain ⟨f,rfl⟩ := h
  exact ⟨unit*f^2,by rw [Nat.mul_comm 2 n,pow_mul]; ring⟩

-- Binary Pauli labels: time evolution C and the boundary sign S.
def evolve {R : Type*} [CommRing R] (h : R) (p : R×R) :=
  (p.1+p.2,h*(p.1+p.2)+p.2)
def reflectLabel {R : Type*} [CommRing R] (h : R) (p : R×R) :=
  (p.1,p.2+h*p.1)

theorem reverses {R : Type*} [CommRing R] [CharP R 2] (h a b : R) :
    evolve h (reflectLabel h (evolve h (reflectLabel h (a,b))))=(a,b) := by
  have hz : (2:R)=0 := CharP.cast_eq_zero R 2
  apply Prod.ext <;> simp only [evolve,reflectLabel]
  · linear_combination (2*h*a+b+a*h^2+b*h)*hz
  · linear_combination (3*a*h^2+2*a*h+2*b*h+b*h^2+a*h^3)*hz

theorem counts (l : ℕ) (hl : 1≤l) :
    4*((3*(2*l)^2*l-2*(2*l)^2)/2)=3*(2*l)^3-4*(2*l)^2 := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hl
  subst l
  have h : 3*(2*(1+r))^2*(1+r) = 2*(2*(1+r))^2 +
      2*(2*(1+r)^2*(1+3*r)) := by ring
  have h' : 3*(2*(1+r))^3 = 4*(2*(1+r))^2 +
      4*(2*(1+r)^2*(1+3*r)) := by ring
  rw [h,h']
  omega

end Reflection110
