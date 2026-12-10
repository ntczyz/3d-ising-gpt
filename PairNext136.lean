import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace PairNext136

theorem trace_factor {R : Type*} [CommRing R] (a b c : R) :
    a*b*c*(a+b+c)+(a*b+b*c+c*a)+(a*b*c)^2+1 =
    (1+a*b)*(1+b*c)*(1+c*a) := by ring

/-- The single Weyl alternant leaves four distinct binomial ratios. -/
theorem leading_moment (j : ℚ) (h1 : j+1≠0) (h2 : j+2≠0) :
    let a := j/(j+1)
    let b := j*(j-1)/((j+1)*(j+2))
    1-2*a^2-b^2+2*b*a^2=4*(2*j+1)^2/((j+1)^3*(j+2)^2) := by
  dsimp only
  field_simp [h1,h2]
  ring

/-- Cubic term in the sum of the four inverse-hyperbolic-sine dispersions. -/
theorem dispersion_insert (x₀ x₁ x₂ x₃ z : ℚ) :
    let X := x₀+x₁+x₂+x₃
    let U₂ := x₀^2+x₁^2+x₂^2+x₃^2
    let U₃ := x₀^3+x₁^3+x₂^3+x₃^3
    4*z^2+(1/2+z^2)*(4-z*X)-
      ((1-z*x₀)^3+(1-z*x₁)^3+(1-z*x₂)^3+(1-z*x₃)^3)/6 =
      4/3+(8-U₂/2)*z^2+(-X+U₃/6)*z^3 := by dsimp only; ring

theorem amplitude_insert (x₀ x₁ x₂ x₃ z : ℚ) :
    let V := x₁+x₂+x₃
    let X := x₀+V
    let U₂ := x₀^2+x₁^2+x₂^2+x₃^2
    let J₂ := 6-U₂/2-(x₁^2+x₂^2+x₃^2+V^2)/4
    3+6*z^2-((1-z*x₀)^2+(1-z*x₁)^2+(1-z*x₂)^2+(1-z*x₃)^2)/2-
      ((2-z*(x₁+x₂))^2+(2-z*(x₁+x₃))^2+(2-z*(x₂+x₃))^2)/4 =
      -2+(X+2*V)*z+J₂*z^2 := by dsimp only; ring

/-- Five inserted moments, with their common (j+1)^3(j+2)^2 removed. -/
theorem third_over_leading (j : ℚ) (hm : 2*j-1≠0) (hp : 2*j+1≠0) :
    let M := 4*(2*j+1)^2
    let J₁ := 4*(2*j+1)*(5*j+1)
    let J₂ := -(j-1)*(7*j^2-9*j-4)/(2*j-1)
    let B₂ := 6*(3*j^2+2*j+1)/(2*j-1)
    let B₃ := -(j^3+14*j^2-7*j+10)/(6*(2*j-1))
    (-2*M+4*J₁+16*J₂-(2*j+1)*M/3-4*(2*j-1)*B₂-16*(2*j-2)*B₃)/M =
      -(4*j^4-12*j^3-38*j^2+12*j+25)/((2*j-1)*(2*j+1)^2) := by
  dsimp only
  apply (div_eq_div_iff (mul_ne_zero (by decide : (4:ℚ)≠0) (pow_ne_zero 2 hp))
    (mul_ne_zero hm (pow_ne_zero 2 hp))).2
  field_simp [hm]
  ring

#print axioms trace_factor
#print axioms leading_moment
#print axioms dispersion_insert
#print axioms amplitude_insert
#print axioms third_over_leading
end PairNext136
