import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Coefficient-level identities used for the one exceptional cut.
All ring statements are valid at formal weights, before specialization.
The geometric path decomposition is explained in Plane189.md. -/
namespace Pair189
variable {R : Type*} [CommRing R]

-- Four limbs a,b,c,d, a shared segment e separating the two pairs.
def Ursell2 (p q r four : R) := p + q + r - four
theorem four_tree (a b c d e : R) :
    Ursell2 (a*b*(c*d)) (a*e*c*(b*e*d)) (a*e*d*(b*e*c)) (a*b*c*d)
       = 2*a*b*c*d*e^2 := by
  unfold Ursell2
  ring

-- The single-cycle version, after multiplication by the squared denominator.
theorem four_cycle (a b c d : R) :
    Ursell2 ((a+b*c*d)*(c+d*a*b)) ((a*b+c*d)*(b*c+d*a))
      ((d+a*b*c)*(b+c*d*a)) ((a*c+b*d)*(1+a*b*c*d))
      = 2*(a*c*(b^2+d^2)+b*d*(a^2+c^2)) := by
  unfold Ursell2
  ring

-- Perturb one horizontal edge by e, retaining only its linear response.
theorem inserted (u v w e : R) (he : e^2 = 0) :
    (u+e*v)*(1-e*w) = u+e*(v-u*w) := by
  linear_combination -v*w*he

-- Lowest vertical degree transfers. The height zero term is reset at
-- a meeting. K is the free step, L is the coincident-column step.
def K (p : R × R) := (p.1,2*p.1+p.2)
def L (p : R × R) := ((0:R),p.2)
def read (a b : R) (p : R × R) := b*p.1+a*p.2
theorem walk (a b : R) (p : R × R) :
    read a b (K p) = read a (b+2*a) p ∧ read a b (L p) = read a 0 p := by
  simp only [K,L,read]
  constructor <;> ring

-- The diagonal W-constraint after convolving with the difference-walk
-- resolvent. No division by B is required in the certificate.
theorem restart (B W : R)
    (renew : W=B^3-B-(B-1)*(W+2*B)) :
    B*W=B*(B-1)^2 := by
  linear_combination renew

theorem propagator (B P d W : R) (normal : W=(B-1)^2) :
    (B^2-1+2*d*B)*P-(W+2*B)*P=2*(d*B-1)*P := by
  rw [normal]
  ring

-- The suffix starts at distance d. Z propagates the first vertical
-- coefficient and includes the last part after the first return.
theorem suffix (B d Y : R) :
    (2*d*B-1)*Y+Y*(B^2-B)=(2*d*B+B^2-B-1)*Y := by ring

-- Split the order-four covariance into two unpaired paths and the
-- two overlap terms. This identity also fixes the signs of subtractions.
theorem local_sum (a0 a1 w0 w1 corner n unit : R) :
    -4*((2*a0+2*unit)+4*(2*a1+2*n)+2*(2*a0-2*unit)+2*a1)
       -2*(2*w0+2*(2*w1+2*corner)) =
      -4*(6*a0-2*unit+10*a1+8*n)-2*(2*w0+4*w1+4*corner) := by ring

-- Coefficient form of the geometric sums of the separated pairs.
theorem merge (U T D B d Y : R) :
    (U+6*T+D)*Y+T*(2*d*B+B^2-B-1)*Y =
      (U+D+(5+B^2-B)*T+2*B*(d*T))*Y := by ring

#print axioms four_tree
#print axioms four_cycle
#print axioms inserted
#print axioms walk
#print axioms restart
#print axioms propagator
#print axioms suffix
#print axioms local_sum
#print axioms merge
end Pair189
