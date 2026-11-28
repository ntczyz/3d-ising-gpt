import Count59
namespace NoRange88

-- Odd functions on two Ising spins have two linear coordinates.
def spin (x : Bool) : ℝ := if x then 1 else -1
theorem odd_pair (f : Bool → Bool → ℝ) (odd : ∀ x y, f (!x) (!y) = -f x y)
    (x y : Bool) :
    f x y = (f true true + f true false)/2 * spin x +
      (f true true - f true false)/2 * spin y := by
  have ht := odd true true
  have hf := odd true false
  simp only [Bool.not_true,Bool.not_false] at ht hf
  cases x <;> cases y <;> simp [spin] <;> linarith

noncomputable def d (p q r : ℝ) := 1+q*r-p*(q+r)
noncomputable def m (p q r : ℝ) := p+q+r+p*q*r
noncomputable def z (p q r : ℝ) := 1+p*q+p*r+q*r

theorem pair_denom (p q r : ℝ) :
    z p q r ^ 2 - m p q r ^ 2 = (1-p^2)*(1-q^2)*(1-r^2) := by
  unfold z m
  ring

-- The theta endpoint marginal contributes -2 times the endpoint-pair
-- precision. Each of the three effective cycles contributes once.
-- This is the resulting numerator, with all denominators cleared.
theorem theta_numerator (p q r : ℝ) :
    2*m p q r*d p q r*d q r p*d r p q
    - (q+r)*(1+q*r)*(1-p^2)*d q r p*d r p q
    - (r+p)*(1+r*p)*(1-q^2)*d r p q*d p q r
    - (p+q)*(1+p*q)*(1-r^2)*d p q r*d q r p
      = -4*p*q*r*(1-p^2)*(1-q^2)*(1-r^2) := by
  unfold d m
  ring

-- Interior inverse-row cancellation for the two directed arc products
-- on an inhomogeneous cycle. a,b are the incident edge weights and
-- X,Y are the products on the remaining portions of the two arcs.
theorem cycle_row (a b X Y : ℝ) :
    ((1-a^2)*(1-b^2)+a^2*(1-b^2)+b^2*(1-a^2))*(a*X+b*Y)
      -a*(1-b^2)*(X+a*b*Y)-b*(1-a^2)*(Y+a*b*X) = 0 := by ring

theorem cycle_diag (a b X : ℝ) :
    ((1-a^2)*(1-b^2)+a^2*(1-b^2)+b^2*(1-a^2))*(1+a*b*X)
      -a*(1-b^2)*(a+b*X)-b*(1-a^2)*(b+a*X)
      =(1-a^2)*(1-b^2)*(1-a*b*X) := by ring
theorem contraction_constants :
    let delta := (1+(1:ℚ)/100)^6-1
    delta < 1 ∧ delta/(1-delta)<1 ∧ (11/9:ℚ)^3-1<1 := by native_decide
end NoRange88
