import Reciprocal135
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity

namespace RegularFreedom136
open Reciprocal135

def damp {F : Type*} [Field F] (a b c : F) := a*b+b*c+c*a+a*b*c

def perturb {F : Type*} [Field F] (scale L : F) (m d : ℕ) (x y z : F) : F :=
  let a := invCoord x
  let b := invCoord y
  let c := invCoord z
  scale * (oddCoord x * oddCoord y * oddCoord z) * (a*b*c)^m /
    (1+L*damp a b c)^(m+d)

def unitRatio {F : Type*} [Field F] (h : F) := (1+h)/(1-h)

theorem invert_first {F : Type*} [Field F] (c L x y z : F) (m d : ℕ)
    (hx : x ≠ 0) (h1 : 1-x ≠ 0) :
    perturb c L m d x⁻¹ y z = -perturb c L m d x y z := by
  unfold perturb
  rw [invCoord_invert hx h1, oddCoord_invert hx h1]
  ring

theorem ratio_reverses {F : Type*} [Field F] (h : F) :
    unitRatio (-h) = (unitRatio h)⁻¹ := by
  simp [unitRatio, sub_eq_add_neg]

theorem perturb_face {F : Type*} [Field F] (c L x y : F) (m d : ℕ) :
    perturb c L (m+1) d x y 0 = 0 := by simp [perturb, invCoord]

theorem damp_cycle {F : Type*} [Field F] (a b c : F) :
    damp a b c = damp b c a := by unfold damp; ring

theorem one_plus_four {F : Type*} [Field F] (x : F) (hx : 1-x ≠ 0) :
    oddCoord x ^ 2 = 1+4*invCoord x := by
  unfold oddCoord invCoord
  field_simp [hx]
  ring

theorem arithmetic_unit {R : Type*} [CommRing R] (s h r : R)
    (eqn : (1-s*h)*r = 1+s*h) : r-1 = s*(h*(r+1)) := by
  linear_combination eqn

/-- Every appearance of the longitudinal variable in the damping polynomial
    spends at least one transverse exponent. This bounds the pole at one. -/
theorem pole_budget (m l j k iy iz ix : ℕ) (hl : 1 ≤ l)
    (hx : ix ≤ iy+iz) (hy : m*l+iy ≤ j) (hz : m*l+iz ≤ k) (hm : 1 ≤ m) :
    (2*(m*l+ix)+l) + (2*m-2) ≤ 2*(j+k)-1 := by
  have extra : (2*m-1) ≤ (2*m-1)*l := Nat.le_mul_of_pos_right _ hl
  have linear : (2*m-1)*l+l = 2*(m*l) := by
    calc
      _ = (2*m-1+1)*l := by ring
      _ = _ := by rw [Nat.sub_add_cancel (show 1 ≤ 2*m by omega)]; ring
  omega

theorem real_majorant (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a*b*c*((1+2*a)*(1+2*b)*(1+2*c)) ≤ 19*damp a b c*(1+damp a b c) := by
  apply sub_nonneg.mp
  unfold damp
  ring_nf
  positivity

theorem odd_majorant (x : ℝ) (h : 1-x ≠ 0) :
    oddCoord x ≤ 1+2*invCoord x := by
  have eq : 1+2*invCoord x-oddCoord x = 2*x^2/(1-x)^2 := by
    unfold invCoord oddCoord
    field_simp [h]
    ring
  apply sub_nonneg.mp
  rw [eq]
  positivity

theorem twice_correction {R : Type*} [CommRing R] (h s r u : R)
    (inverse : (1-s*h)*u=1) (rel : (1-s*h)*r=1+s*h) :
    r-1 = 2*s*h*u := by
  calc
    _ = (r-1)*((1-s*h)*u) := by rw [inverse,mul_one]
    _ = ((1-s*h)*r-(1-s*h))*u := by ring
    _ = _ := by rw [rel]; ring

#print axioms invert_first
#print axioms ratio_reverses
#print axioms perturb_face
#print axioms one_plus_four
#print axioms arithmetic_unit
#print axioms pole_budget
#print axioms real_majorant
#print axioms odd_majorant
#print axioms twice_correction
end RegularFreedom136
