import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! One central Ising column coupled to d leaf columns.
x=s^2, s is the vertical bond activity. The horizontal marker is independent.
The inputs are unscaled low-order Perron equations for the star. -/
namespace Star189
variable {R : Type*} [CommRing R]

def quartic (d x a b : R) :=
  (1-x)*(2*d*a*b - d^2*x*a^4)

structure Low (d x a b c : R) : Prop where
  first : (1-x)*a=1
  pair : (1-x)*c=1+2*x*a
  third : (1-x)*b=x*(d-1)*(a+c)-d*x*a^2

theorem reduced {d x a b c : R} (eq : Low d x a b c) :
    (1-x)^2*c=1+x ∧ (1-x)^3*b=(d-2)*x := by
  have h : (1-x)^2*c=1+x := by
    linear_combination (1-x)*eq.pair+2*x*eq.first
  refine ⟨h,?_⟩
  calc
    _ = x*(d-1)*((1-x)*((1-x)*a)+(1-x)^2*c)-d*x*((1-x)*a)^2 := by
      linear_combination (1-x)^2*eq.third
    _ = _ := by rw [eq.first,h]; ring

theorem factor {d x a b c : R} (eq : Low d x a b c) :
    (1-x)^3*quartic d x a b=d*(d-4)*x := by
  calc
    _ = 2*d*((1-x)*a)*((1-x)^3*b)-d^2*x*((1-x)*a)^4 := by
      unfold quartic
      ring
    _ = _ := by rw [eq.first,(reduced eq).2]; ring

theorem vanish [IsDomain R] {x a b c : R} (eq : Low 4 x a b c) :
    quartic 4 x a b=0 := by
  have nz : (1-x)≠0 := by
    intro z
    have e := eq.first
    rw [z,zero_mul] at e
    exact zero_ne_one e
  apply mul_left_cancel₀ (pow_ne_zero 3 nz)
  rw [factor eq,sub_self,mul_zero,zero_mul,mul_zero]

theorem anisotropic (v : R) :
    4*(-3*v)+6*(2*v)=0 := by ring

structure High (x a b c d e f : R) : Prop where
  toLow : Low 4 x a b c
  triple : (1-x^2)*f=1+3*x*a+3*x*c
  pair4 : (1-x)*e=x*(2*b+2*a+4*c)+2*x^2*f-4*x*a*c
  single5 : (1-x)*d=3*x*(b+e)+3*x*c+3*x^2*f-4*x*a*b-(4*x*b+6*x*c)*a

theorem triple_scaled {x a b c d e f : R} (h : High x a b c d e f) :
    (1-x)^3*(1+x)*f=1+4*x+x^2 := by
  calc
    _ = (1-x)^2+3*x*(1-x)*((1-x)*a)+3*x*((1-x)^2*c) := by
      linear_combination (1-x)^2*h.triple
    _ = _ := by rw [h.toLow.first,(reduced h.toLow).1]; ring

theorem pair_scaled {x a b c d e f : R} (h : High x a b c d e f) :
    (1-x)^4*(1+x)*e=2*x*(1+x^2) := by
  calc
    _ = x*(2*((1-x)^3*b)*(1+x)+2*(1-x)^2*(1+x)*((1-x)*a)
               +4*(1-x)*(1+x)*((1-x)^2*c)) +
        2*x^2*((1-x)^3*(1+x)*f)-4*x*(1+x)*((1-x)*a)*((1-x)^2*c) := by
          linear_combination (1-x)^3*(1+x)*h.pair4
    _ = _ := by rw [h.toLow.first,(reduced h.toLow).1,(reduced h.toLow).2,triple_scaled h]; ring

theorem single_scaled {x a b c d e f : R} (h : High x a b c d e f) :
    (1-x)^5*(1+x)*d= -x*(3*x^2+4*x+3)*(1+x) := by
  calc
    _ = 3*x*((1-x)*(1+x)*((1-x)^3*b)+(1-x)^4*(1+x)*e)
        +3*x*(1-x)^2*(1+x)*((1-x)^2*c)
        +3*x^2*(1-x)*((1-x)^3*(1+x)*f)
        -4*x*(1+x)*((1-x)*a)*((1-x)^3*b)
        -(4*x*((1-x)^3*b)+6*x*(1-x)*((1-x)^2*c))*(1+x)*((1-x)*a) := by
          linear_combination (1-x)^4*(1+x)*h.single5
    _ = _ := by
      rw [h.toLow.first,(reduced h.toLow).1,(reduced h.toLow).2,triple_scaled h,pair_scaled h]
      ring

def sixth (x a b c d f : R) :=
  (1-x)*(4*(b^2+2*a*d)+4*x*f^2-64*x*a^3*b+64*x^2*a^6-24*x*a^2*c^2)

theorem survives {x a b c d e f : R} (h : High x a b c d e f) :
    (1-x)^5*(1+x)^2*sixth x a b c d f =
      -4*x*(11*x^4+48*x^3+70*x^2+48*x+11) := by
  calc
    _ = 4*((1+x)^2*((1-x)^3*b)^2 + 2*((1-x)*a)*(1+x)*((1-x)^5*(1+x)*d)) +
        4*x*((1-x)^3*(1+x)*f)^2
        -64*x*(1+x)^2*((1-x)*a)^3*((1-x)^3*b)
        +64*x^2*(1+x)^2*((1-x)*a)^6
        -24*x*(1+x)^2*((1-x)*a)^2*((1-x)^2*c)^2 := by
          unfold sixth
          ring
    _ = _ := by
      rw [h.toLow.first,(reduced h.toLow).1,(reduced h.toLow).2,triple_scaled h,single_scaled h]
      ring

#print axioms reduced
#print axioms factor
#print axioms vanish
#print axioms anisotropic
#print axioms triple_scaled
#print axioms pair_scaled
#print axioms single_scaled
#print axioms survives
end Star189
