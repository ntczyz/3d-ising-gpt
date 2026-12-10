import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace PortLead146

/-- The two crossing pairings of four ordered insertion times contribute equally. -/
theorem same_leaf_subtraction {R : Type*} [CommRing R] (v : R) (p q r : ℕ) :
    2*(v^(p+r)+v^((p+q)+(q+r))+v^((p+q+r)+q))-2*v^(p+r) =
      4*v^(p+2*q+r) := by
  rw [show (p+q)+(q+r)=p+2*q+r by omega,show (p+q+r)+q=p+2*q+r by omega]
  ring

/-- Linear response of the four signed Pfaffian products about the bare time chain,
after division by the common positive v power. -/
theorem source_response {R : Type*} [CommRing R] (x y g : R) :
    (x*y+1)-(x+y)+g*(x+y)-g*(x*y+1) = (x-1)*(y-1)*(1-g) := by ring

theorem cancelled_response {R : Type*} [CommRing R] (x y g : R)
    (h : x=1 ∨ y=1 ∨ g=1) : (x-1)*(y-1)*(1-g)=0 := by
  rcases h with h|h|h <;> simp [h]

/-- Outer transverse weights depend only on the span of the four insertion times. -/
theorem join_span {R : Type*} [CommMonoid R] (v : R) (p q r : ℕ) :
    v^(p+2*q+r)*v^(p+r) = (v^2)^(p+q+r) := by
  rw [← pow_add,←pow_mul]
  congr 1
  omega

/-- Closed forms for the two double sums that factor the marked-edge generating function. -/
theorem geometric_factors (u P Q W : ℝ) (hp : 1-P≠0) (hq : 1-Q≠0)
    (hw : 1-W≠0) (hu : 1-u*Q≠0) :
    Q/((1-Q)^2*(1-W))+Q*W/((1-Q)*(1-W)^2) =
      Q*(1-Q*W)/((1-Q)^2*(1-W)^2) ∧
    1/((1-P)^2*(1-u*Q))+Q/((1-P)*(1-Q)*(1-u*Q)) =
      (1-P*Q)/((1-P)^2*(1-Q)*(1-u*Q)) := by
  constructor <;> field_simp <;> ring

theorem outer_infinite (u x : ℝ) (hu : 1-u≠0) :
    1+u/(1-u)*(1-x) = (1-u*x)/(1-u) := by field_simp; ring

/-- Algebraic normalization of the complete three-gap rational generator. -/
theorem generator (u x y z : ℝ) (hu : 1-u≠0) (hx : 1-x≠0) (hz : 1-z≠0)
    (hp : 1-u*x≠0) (hq : 1-u*y≠0) (hw : 1-u*z≠0) (huq : 1-u^2*y≠0) :
    4*(1-u)^3 * (x*(1+u/(1-u)*(1-x))/(1-x)^2) *
      (z*(1+u/(1-u)*(1-z))/(1-z)^2) *
      (u*y*(1-u^2*y*z)/((1-u*y)^2*(1-u*z)^2)) *
      ((1-u^2*x*y)/((1-u*x)^2*(1-u*y)*(1-u^2*y))) =
    4*(1-u)*x*z*(u*y)*(1-u^2*x*y)*(1-u^2*y*z) /
      ((1-x)^2*(1-z)^2*(1-u*x)*(1-u*z)*(1-u*y)^3*(1-u^2*y)) := by
  rw [outer_infinite u x hu,outer_infinite u z hu]
  generalize 1-u = d₀ at *
  generalize 1-x = d₁ at *
  generalize 1-z = d₂ at *
  generalize 1-u*x = d₃ at *
  generalize 1-u*z = d₄ at *
  generalize 1-u*y = d₅ at *
  generalize 1-u^2*y = d₆ at *
  generalize 1-u^2*x*y = n₁ at *
  generalize 1-u^2*y*z = n₂ at *
  field_simp
  <;> ring

/-- Coefficients of the infinite generator after the common factor
4 (1-u) u v^(A+C) has been removed. -/
def ext (u : ℚ) (n : ℕ) := ((List.range (n+1)).map fun h => (n-h+1:ℕ)*u^h).foldl (·+·) 0
def mid (u : ℚ) (n : ℕ) := ((List.range (n+1)).map fun h =>
  ((n-h+2:ℕ)*(n-h+1:ℕ):ℚ)/2*u^(n-h)*(u^2)^h).foldl (·+·) 0
def coef (u : ℚ) (A B C : ℕ) : ℚ := ([0,1].map fun (i : ℕ) =>
  ([0,1].map fun (j : ℕ) =>
    if i+1≤A && i+j+1≤B && j+1≤C then
      (-u^2)^(i+j)*ext u (A-1-i)*mid u (B-1-i-j)*ext u (C-1-j)
    else 0).foldl (·+·) 0).foldl (·+·) 0

theorem four_gap_checks : let u:ℚ := 1/9
    coef u 1 1 1=1 ∧ coef u 1 2 1=u*(u+3) ∧
    coef u 1 3 1=u^2*(u^2+3*u+6) ∧ coef u 1 2 3=u*(u^3+4*u^2+7*u+9) ∧
    coef u 3 2 1=coef u 1 2 3 := by native_decide

/-- The finite-free and bi-infinite consecutive coefficients differ by both exterior tails. -/
theorem consecutive (v : ℝ) (hu : 1-v^2≠0) :
    4*v^4*(1-v^2)^3*(1+v^2/(1-v^2))^2 = 4*v^4*(1-v^2) := by
  field_simp
  <;> ring

/-- Symmetrizing the two odd-spectrum pairings, prior to summing all distinct pairs. -/
theorem spectral_pair {R : Type*} [CommRing R] (a b : R) (A C : ℕ) :
    a^A*b^C+b^A*a^C-a^A*a^C-b^A*b^C = -(a^A-b^A)*(a^C-b^C) := by ring

#print axioms same_leaf_subtraction
#print axioms source_response
#print axioms cancelled_response
#print axioms join_span
#print axioms geometric_factors
#print axioms outer_infinite
#print axioms generator
#print axioms four_gap_checks
#print axioms consecutive
#print axioms spectral_pair
end PortLead146
