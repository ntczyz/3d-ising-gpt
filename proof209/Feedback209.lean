import Digits209
namespace Return209
open Saturate208
variable {R : Type} [CommRing R]
variable {z a : R}

theorem bare (h2 : (2:R)=0) (ha : a*(1+z^2)=1) :
    (z*a)^2*(z^3+(1+z^2)^2*z^7*a^4+(1+z^2)*z^5*a^4)=z^5*a^5 := by
  linear_combination (a^5*z^11 + a^5*z^9 + a^5*z^7 + a^4*z^9 + a^4*z^5 - 2*a^4*z^3 + 2*a^4*z + a^3*z^7 - a^3*z^5 + 2*a^3*z^3 - 4*a^3*z + a^2*z^5 - 2*a^2*z^3 + 4*a^2*z + 2*a*z^3 - 4*a*z + 2*z) * ha + (-a^5*z + 3*a^4*z - 4*a^3*z + 4*a^2*z - 3*a*z + z) * h2

theorem mixed (h2 : (2:R)=0) (ha : a*(1+z^2)=1) (Q : R) :
    (z*a)^2*(z^8+(1+z^2)^2*(Q^4+z^4)+
    (1+z^2)*(z*a)^2*(z^4*Q^4+Q^4+z^4))=z*((z*a)*Q^4+z^5*a^3) := by
  linear_combination (Q^4*a^3*z^8 + Q^4*a^3*z^4 + Q^4*a^2*z^6 - Q^4*a^2*z^4 + 2*Q^4*a^2*z^2 - 2*Q^4*a^2 + 2*Q^4*a*z^4 - Q^4*a*z^2 + 4*Q^4*a + 2*Q^4*z^2 - 4*Q^4 + a^3*z^8 + a^2*z^6 - 2*a^2*z^4 + 2*a^2*z^2 - 2*a^2 + 2*a*z^8 + 2*a*z^4 - 4*a*z^2 + 6*a + 2*z^6 - 2*z^4 + 4*z^2 - 8) * ha + (Q^4*a^3 - 3*Q^4*a^2 + 4*Q^4*a + Q^4*z^2 - 2*Q^4 + a^3 - 4*a^2 + 7*a + z^6 - z^4 + 2*z^2 - 4) * h2

theorem substitute (h2 : (2:R)=0) (ha : a*(1+z^2)=1) :
    (z*a)^3*z^5*(a+a^3+a^5)+(z*a)^2*a^2+(z*a)^4*a^4 =
    (z*a)^2+(z*a)*(z^3+z^5+z^7)*a^3 := by
  linear_combination (a^7*z^6 - a^7*z^4 + 2*a^7*z^2 - 2*a^7 + a^6*z^4 - 2*a^6*z^2 + 4*a^6 + a^5*z^6 - a^5*z^4 + 2*a^5*z^2 - 4*a^5 + a^4*z^4 - 2*a^4*z^2 + 4*a^4 - a^3*z^4 + a^3*z^2 - 2*a^3 - a^2*z^2 + 2*a^2 - 2*a) * ha + (a^8 - 3*a^7 + 4*a^6 - 4*a^5 + 3*a^4 - 2*a^3 + 2*a^2 - a) * h2

theorem root (h2 : (2:R)=0) (ha : a*(1+z^2)=1) {D : R} (hd : D^2+D=(z*a)^2*a^2) :
    (D+(z*a)^2)^2+(D+(z*a)^2)=z^4*a^3 := by
  linear_combination hd + (2*D*a + a^3*z^2 - a^2*z^2 + 2*a^2) * ha + (-D*a^2 + D*a - a^3 + a^2) * h2

/-- Package both outputs so the quadratic and the feedback use
    the very same root. All denominators are cleared. -/
theorem feedback (h2 : (2:R)=0) (ha : a*(1+z^2)=1) {Q : R} (hQ : Q = (z*a)*(a^2+Q^2)) :
    let D := z*a*Q
    let A := D+(z*a)^2
    let s := z^5*(a+a^3+a^5)+(z*a)*Q^4
    (A^2+A=z^4*a^3) ∧
    (z*a)^3*s=A+(z*a)*(z^3+z^5+z^7)*a^3 := by
  let D := z*a*Q
  have hd : D^2+D=(z*a)^2*a^2 := by
    dsimp only [D]
    linear_combination (z*a)*hQ+((z*a)^2*Q^2)*h2
  have hh : D^2 = D + (z*a)^2*a^2 := by
    linear_combination hd + (-D)*h2
  have f : D^4 = D + (z*a)^2*a^2 + (z*a)^4*a^4 := by
    rw [show D^4=(D^2)^2 by ring,hh,square_sum h2,hh]
    ring
  refine ⟨root h2 ha hd,?_⟩
  calc
    _ = (z*a)^3*z^5*(a+a^3+a^5)+D^4 := by dsimp only [D];ring
    _ = _ := by rw [f]; linear_combination substitute h2 ha

#print axioms bare
#print axioms mixed
#print axioms root
#print axioms feedback
end Return209
