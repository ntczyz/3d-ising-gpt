import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sum over all locations of the exceptional cut, at the first
vertical degree. The common denominator in h is (1-h)^4*(1+h+h^2)^4.
The six numerators below are the separately reduced parts of the
two-variable computation in SumPlane189.py. -/
namespace Sum189
variable {R : Type*} [CommRing R]

def L (h : R) := 1-h
def M (h : R) := 1+h+h^2
def C (h : R) := 1+h

def middle (h : R) :=
  4*h^2*(h^12+8*h^11+54*h^10+102*h^9+163*h^8+276*h^7+
         431*h^6+400*h^5+302*h^4+302*h^3+317*h^2+184*h+52)

def axis (h : R) :=
  4*h^2*(h+1)^2*(2*h^7+8*h^6+18*h^5+20*h^4+17*h^3+15*h^2+21*h+7)

def one (h : R) :=
  8*h^2*(h^8+3*h^7-8*h^6-32*h^5-56*h^4-64*h^3-61*h^2-39*h-14)

def two (h : R) := -8*h^3*(h^2+4*h+1)

def terminal (h : R) :=
  2*h*(h+1)*(h^10+9*h^9+30*h^8+76*h^7+134*h^6+146*h^5+
      91*h^4+55*h^3+56*h^2+40*h+10)

def total (h : R) :=
  2*h*(h+1)*(3*h^12-h^11-7*h^10+h^9+128*h^8+372*h^7+525*h^6+
           457*h^5+391*h^4+375*h^3+256*h^2+84*h+8)

set_option maxHeartbeats 1400000 in
theorem six (h : R) :
    (-4*h)*L h^4*M h^4 + terminal h*L h^2 + axis h*L h*M h +
      one h*L h^2*M h + two h*L h^2*M h^3 + middle h = total h := by
  unfold L M terminal axis one two middle total
  ring

-- x=h/(1+h)^2, B=(1+h)/(1-h), V=1/(1-x).
-- After multiplication by x^2*(1+h)^4*L^4*M^4, the partial fraction
-- form is polynomial. This statement uses no inverse of a zero series.
set_option maxHeartbeats 2000000 in
theorem split (h : R) :
    h^2 * total h =
    (8*h^2*C h^4 - 4*h^2*C h^3*L h - 4*h^2*C h*L h^3
       + (16*C h-10*L h)*h*C h^2*L h^3 + 3*(L h-C h)*C h^4*L h^3)*M h^4
    + h^2*L h^4*(-4*C h^2*M h^3+2*C h^4*M h^2+4*C h^6*M h-16*C h^8) := by
  unfold total L M C
  ring

theorem coefficient (r b b1 b2 q : ℚ) :
    4*(8*r*q-4*(2*(r-1)+1)*b-4*b+16*b1-3*b2-4+2*r+
       4*(r*(r+1)/2)-16*(r*(r+1)*(r+2)/6)) =
    4*(8*r*q-8*r*b+16*b1-3*b2-(8*r^3+18*r^2+4*r+12)/3) := by ring

#print axioms six
#print axioms split
#print axioms coefficient
end Sum189
