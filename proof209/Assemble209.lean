import Trace209
namespace Return209
variable {S : Type} [CommRing S]

/-- Multiplication by b=1+z² has already cleared the lattice
    Green-function denominators. All error terms P,W are kept. -/
theorem convert_energy [IsDomain S] {V E z v C g R J W M T P p : S}
    (hn : 8*V ≠ 0) (hV : V=1-z^2) (hv : V*v=z^2)
    (he : 4*V*E=3*z*(C-z))
    (hc : z*(C-g)=V*(-4*R-8*J+16*W))
    (hg : 1+z^2-6*z*g=V*(1-4*M+16*(M^2-T)+32*P)) (hm : M-v=2*p) :
    E=p+2*(T-M^2)-4*P-3*R-6*J+12*W := by
  apply mul_left_cancel₀ hn
  linear_combination 2*he+6*hc-hg+4*V*hm+4*hv-hV

theorem divide_trace {M D v P U j k : S}
    (hm : M=3*D-2*(v+v^2)+4*U+8*j)
    (hd : D=v+2*P+8*k) :
    M-v=2*(3*P-v^2+2*U+4*(3*k+j)) := by
  linear_combination hm+3*hd

theorem rational_shift (h4 : (4:S)=0) (v : S) :
    v^2*(1+v)*(1+2*v)+v^3=(v^2+2*v^4)*(1+2*v)^2 := by
  linear_combination (-2*v^6 - 2*v^5 - v^4) * h4

theorem rational_cross (h2 : (2:S)=0) (v : S) :
    v^2*(1+v)^2+v^3*(1+v)+v^4=v^2+v^3+v^4 := by
  linear_combination (v^4 + v^3) * h2

theorem D_cube (h2 : (2:S)=0) {a e v : S} (ha : a^2+a=v^2) (he : e^2+e=v^5) :
    (a+v^2+e+v^3)^2+(a+v^2+e+v^3)=(v+v^2)^3 := by
  linear_combination ha + he + (a*e + a*v^3 + a*v^2 + e*v^3 + e*v^2 - v^4 + v^2) * h2

theorem D_pairs (h2 : (2:S)=0) {A v : S} (ha : A^2+A=v^2+v^3) :
    (A+v^2)^2+(A+v^2)=(v+v^2)*v^2 := by
  linear_combination ha + (A*v^2 + v^2) * h2

/-- a,d,e,f are the four candidate orbits 2,3,5,7. A is the
    arbitrary lift of the first bit. h,j,k allow arbitrary choices
    of lifts from modulus two. Neither e nor A survives. -/
theorem assemble (h4 : (4:S)=0) (v a d e f A h j k : S) :
    3*(a+3*d-2*v^3+2*e+2*f)-v^2+
    2*(a+v^2+e+v^3+2*h)+2*(A+v^2+2*j)-3*(v^2+2*v^4)+
    2*(A+v^2+v^3+v^4+2*k)=a+d+2*(f+v^2+v^3) := by
  linear_combination (A + a + 2*d + 2*e + f + h + j + k - v^4 - v^3) * h4

#print axioms convert_energy
#print axioms divide_trace
#print axioms rational_shift
#print axioms D_cube
#print axioms D_pairs
#print axioms assemble
end Return209
