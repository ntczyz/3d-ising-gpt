import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
set_option autoImplicit false
namespace Port219
variable {R : Type} [CommRing R]

theorem seriesPair (x y a b : R) :
    (1+x*a)*(1+y*b)+(1-x*a)*(1-y*b)=2*(1+x*y*(a*b)) := by ring

theorem parallelPair (x y a p : R) (h : a*a=1) (d : p*(1+x*y)=1) :
    (1+a*x)*(1+a*y)=(1+x*y)*(1+a*(p*(x+y))) := by
  linear_combination x*y*h - a*(x+y)*d

theorem doubleChange (x y u v p q : R) (h : p*(1+x*y)=1) (k : q*(1+u*v)=1) :
    q*(u+v)-p*(x+y)=p*q*((u-x)*(1-y*v)+(v-y)*(1-x*u)) := by
  linear_combination -q*(u+v)*h + p*(x+y)*k

theorem starInput (x y z : R) :
    (1+x)*(1+y)*(1+z)-(1-x)*(1-y)*(1-z)=2*(x+y+z+x*y*z) ∧
    (1+x)*(1+y)*(1+z)+(1-x)*(1-y)*(1-z)=2*(1+x*y+x*z+y*z) := by
  constructor <;> ring

theorem starTerm (x y z : R) (hx : x*x=0) (hy : y*y=0) (hz : z*z=0) :
    (1+x*y+x*z+y*z)*(x+y+z-2*x*y*z)=x+y+z+x*y*z := by
  linear_combination (y+z-2*y*y*z-2*y*z*z)*hx + (x+z-2*x*z*z)*hy + (x+y)*hz

-- If each input uses its own terminal tag and the first connecting edge
-- is marked once, the top contribution is read using this relation.
theorem starGap (x y z u : R) (hx : x*x=0) (hy : y*y=0) (hz : z*z=0)
    (h : u*(1+x*y+x*z+y*z)=1) :
    u*(x+y+z+x*y*z)-(x+y+z)=(-2)*x*y*z := by
  rw [←starTerm x y z hx hy hz,←mul_assoc,h]
  ring

#print axioms seriesPair
#print axioms parallelPair
#print axioms doubleChange
#print axioms starInput
#print axioms starTerm
#print axioms starGap
end Port219
