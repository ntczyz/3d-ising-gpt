import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace EighthAngular140

/-- Division at a regular denominator, in the coordinate x=1+u.
    These are the x^0,x^1,x^2 numerator and denominator coefficients
    after multiplying each directional pressure coefficient by x^3. -/
def jets (d₀ d₁ d₂ a b c : ℚ) : ℚ × ℚ × ℚ :=
  (d₀*a, d₁*a+d₀*b, d₂*a+d₁*b+d₀*c)

theorem directional :
    jets (-512) 1792 (-2688) 0 0 0 = (0,0,0) ∧
    jets (-128) 448 (-672) (1/4) (-3/8) (1/4) = (-32,160,-368) ∧
    jets (-256) 896 (-1344) (13/8) (-39/16) (9/16) = (-416,2080,-4512) := by
  norm_num [jets]

theorem unique_jets (d₀ d₁ d₂ a b c A B C : ℚ) (h : d₀ ≠ 0)
    (same : jets d₀ d₁ d₂ a b c = jets d₀ d₁ d₂ A B C) :
    a=A ∧ b=B ∧ c=C := by
  obtain ⟨ha,hb,hc⟩ := Prod.mk.inj same |>.imp_right Prod.mk.inj
  have ea : a=A := mul_left_cancel₀ h ha
  subst A
  have eb : b=B := mul_left_cancel₀ h (add_left_cancel hb)
  subst B
  exact ⟨rfl,rfl,mul_left_cancel₀ h (add_left_cancel hc)⟩

/-- For X and Y the two transverse markers, the simple-pole coefficient
    left after subtracting the generating function of (-1)^n n^2. -/
theorem constant_mode {R : Type*} [CommRing R] (X Y : R) :
    (4*(X^2*Y^6+X^6*Y^2)+9*X^4*Y^4) -
      (2*(X^2*Y^6+X^6*Y^2)+13*X^4*Y^4) =
      2*X^2*Y^2*(X^2-Y^2)^2 := by ring

theorem isotropic (x : ℚ) :
    (17/8)*x^0 - (51/16)*x + (17/16)*x^2 =
      (17/16)*(x-1)*(x-2) := by ring

/-- Clearing (1+u)^3 for the alternating square sequence leaves a
    numerator u(u-1), with its first three coefficients fixed below. -/
theorem square_recurrence {R : Type*} [CommRing R] (n : R) :
    (n+3)^2 - 3*(n+2)^2 + 3*(n+1)^2 - n^2 = 0 := by ring

theorem starts :
    let a := fun n : ℕ => (-1:ℤ)^n*(n:ℤ)^2
    a 0=0 ∧ a 1+3*a 0= -1 ∧ a 2+3*a 1+3*a 0=1 := by decide

/-- Consistency test on the archived degree-ten data: the alternating
    constant which vanishes at degree eight reappears at the next degree. -/
theorem tenth_diagnostic (n : ℚ) :
    (401/16)*(n+1)*(n+2)*(n+3)*(n+4)/24 -
      (2005/32)*(n+1)*(n+2)*(n+3)/6 +
      (4163/64)*(n+1)*(n+2)/2 - (4469/128)*(n+1) + 2589/256 =
      401*n^4/384 + 77*n^2/12 + 679/256 := by ring

#print axioms directional
#print axioms unique_jets
#print axioms constant_mode
#print axioms isotropic
#print axioms square_recurrence
#print axioms starts
#print axioms tenth_diagnostic
end EighthAngular140
