import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace Corridor143

variable {A : Type*} [CommRing A]

/-- Dirichlet boundary at zero and the inhomogeneous half-line resolvent at every site. -/
theorem green_row (r w : A) (n : ℕ) :
    r*((1+w^2)*(r^(n+1)-w^(n+1))-
      w*((r^n-w^n)+(r^(n+2)-w^(n+2)))) =
      (r-w)*(1-r*w)*r^(n+1) := by
  simp only [pow_succ]; ring

/-- Pairing the two geometric sequences after summing their geometric series. -/
theorem geometric_pair (r s w : A) :
    s*r*(1-s*w)-s*w*(1-s*r)=s*(r-w) := by ring

theorem resolvent_split (x c : A) :
    2*x^2=2*(x^2-c^2)+c*((x+c)-(x-c)) := by ring

/-- Both half-line multipliers have square-root discriminants in the same quartic field. -/
theorem common_quartic (a c v m p : A)
    (hm : m^2=(a-c)^2-4*v^2) (hp : p^2=(a+c)^2-4*v^2) :
    ((m+p)^2-2*(a^2+c^2-4*v^2))^2 =
      4*((a^2+c^2-4*v^2)^2-4*a^2*c^2) := by
  have h₁ : (m+p)^2-2*(a^2+c^2-4*v^2)=2*m*p := by linear_combination hm+hp
  rw [h₁]
  calc
    _ = 4*m^2*p^2 := by ring
    _ = _ := by rw [hm,hp]; ring

theorem split_radicals (a c v m p : A)
    (hm : m^2=(a-c)^2-4*v^2) (hp : p^2=(a+c)^2-4*v^2) :
    (p-m)*(p+m)=4*a*c := by linear_combination hp-hm

def den (r s w : A) := (1-r*w)*(1-s*w)

/-- Numerator of the divided difference for arbitrary endpoint spectral modes. -/
theorem cancel_pair (r s x y : A) :
    x*den r s y-y*den r s x = (x-y)*(1-r*s*x*y) := by
  unfold den; ring

/-- Symmetric denominator after eliminating the sign of the square root. -/
theorem cancel_den (r s h g c : A) :
    den r s (h-g*c)*den r s (h+g*c) =
       ((1-r*h)^2-r^2*g^2*c^2)*((1-s*h)^2-s^2*g^2*c^2) := by
  unfold den; ring

theorem raw_limit_plus (v : A) :
    (1+v^2)^2-4*v^2=(1-v^2)^2 := by ring

theorem branch_factors (v z : A) :
    ((1-v^2)^2+(1-v^2)^2*z)^2-4*(1+v^2)^2*(1-v^2)^2*z =
      (1-v^2)^2*((1-v)^2-(1+v)^2*z)*((1+v)^2-(1-v)^2*z) := by ring

/-- A monotone-axis corridor starts and ends with an axial step. -/
theorem directed_count_den (y : A) :
    (1-y)-y*(1+y)=1-2*y-y^2 := by ring

theorem directed_spectral_pair (s y : A) (hs : s^2=2) :
    (1-(1+s)*y)*(1-(1-s)*y) = 1-2*y-y^2 ∧
    (1-(1+s)*y)+(1-(1-s)*y) = 2*(1-y) := by
  constructor
  · linear_combination -y^2*hs
  · ring

theorem numeric_decay :
    3*(109/500 : ℚ)^2*((1+109/500)/(1-109/500))^2 < 346/1000 := by norm_num

#print axioms green_row
#print axioms geometric_pair
#print axioms resolvent_split
#print axioms common_quartic
#print axioms split_radicals
#print axioms cancel_pair
#print axioms cancel_den
#print axioms raw_limit_plus
#print axioms branch_factors
#print axioms directed_count_den
#print axioms directed_spectral_pair
#print axioms numeric_decay
end Corridor143
