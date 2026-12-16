import Digits209
import Mathlib.Tactic.FieldSimp

namespace Return209
variable {F : Type} [CommRing F]

/-- The correction of order seven is f, via u²+u=f. -/
theorem second_as (h2 : (2:F)=0) {a b c d u i j f : F}
    (ha : a^2+a=i) (hb : b^2+b=j)
    (hc : c^2+c=i*a^2) (hd : d^2+d=j*b^2) (hu : u^2+u=f) :
    (a+b+c+d+a*b+u)^2+(a+b+c+d+a*b+u)=
    (i+j)*(a+b)+(i+j)+(i+j)^2+i*j+f := by
  linear_combination (1+i+b^2) * ha + (1+j+i-a) * hb + hc + hd + hu + (a^2*b + a*b^2 + a*b*c + a*b*d + a*b*u + 2*a*b + a*c + a*d - a*i - a*j + a*u + b*c + b*d - b*i - b*j + b*u + c*d + c*u + d*u - i*j) * h2

def p₂ (A y : F) := A+(y+y^3)
def r₄ (A B y : F) := B+(y+y^3)*p₂ A y+y^3+y^6+y^7

theorem quartic (h2 : (2:F)=0) {y A B : F}
    (ha : A^2+A=y^4+y^6)
    (hb : B^2+B=(y^4+y^6)*A+(y^4+y^6)+(y^4+y^6)^2+y^10+y^14) :
    (p₂ A y)^2+p₂ A y=y*(1+y)^3 ∧
    (r₄ A B y)^2+r₄ A B y=y*(1+y)^3*p₂ A y := by
  unfold r₄ p₂
  constructor
  · linear_combination ha + (A*y^3 + A*y + y^6 + y^4 - y^3 - y^2) * h2
  · linear_combination hb + ((y+y^3)^2) * ha + (A*B*y^3 + A*B*y + A*y^10 + 2*A*y^9 + A*y^8 + 4*A*y^7 + A*y^6 + 3*A*y^5 - 2*A*y^2 + B*y^7 + 2*B*y^6 + 2*B*y^4 + B*y^3 + B*y^2 + y^14 + 2*y^13 + 3*y^12 + 2*y^11 + 8*y^10 + 3*y^9 + 6*y^8 + 2*y^7 + 3*y^6 - y^5 - y^3) * h2

theorem theta_shift (h2 : (2:F)=0) {p x r t : F}
    (hp : p^2+p=x) (hr : r^2+r=t^2) (ht : t=x*(p+1)^2) :
    (r+t+x)^2+(r+t+x)=x*p := by
  linear_combination hr + ht + (x) * hp + (r*t + r*x + t^2 + t*x + x^2 + x) * h2

/-- The coefficient version of the trace argument. A predicate records
    membership in the base field without making it the ambient field. -/
theorem no_drop (h2 : (2:F)=0) {x p r : F} (hp : p^2+p=x) (hr : r^2+r=x*p)
    (K : Set F) (basis : ∀ a ∈ K, ∀ b ∈ K, a+b*p=0 → b=0)
    (cl : ∀ a ∈ K, ∀ b ∈ K, a^2+a+b^2*x ∈ K ∧ b^2+b-x ∈ K)
    (irr : ∀ b ∈ K, b^2+b≠x) (a : F) (ha : a ∈ K) (b : F) (hb : b ∈ K) :
    r ≠ a+b*p := by
  intro h
  have eq : (a+b*p)^2+(a+b*p)-x*p=(a^2+a+b^2*x)+(b^2+b-x)*p := by
    linear_combination (b^2) * hp + (a*b*p - b^2*p) * h2
  rw [← h,hr,sub_self] at eq
  have hc := cl a ha b hb
  exact irr b hb (sub_eq_zero.mp (basis _ hc.1 _ hc.2 eq.symm))

section
variable {E : Type} [Field E]

theorem theta_match (h2 : (2:E)=0) {p x U : E} (hn : p≠0)
    (hp : p^2+p=x) (hu : U^2+p*U+x^4*(p+1)^2=0) :
    let r := U/p+x*(p+1)^2+x
    r^2+r=x*p := by
  apply theta_shift h2 hp _ rfl
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  have hw : U^2+p*U=x^4*(p+1)^2 := by
    calc
      _ = (U^2+p*U+x^4*(p+1)^2) + x^4*(p+1)^2 - 2*(x^4*(p+1)^2) := by ring
      _ = _ := by rw [hu,h2,zero_mul,zero_add,sub_zero]
  calc
    _ = U^2+p*U := by field_simp;ring
    _ = _ := by rw [hw,←hp]; ring

#print axioms second_as
#print axioms quartic
#print axioms theta_match
#print axioms no_drop
end
end Return209
