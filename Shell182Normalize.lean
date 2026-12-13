import Shell182Wedge
namespace Shell182
open Finset
variable {R I J : Type} [CommRing R] [Fintype I]

theorem remove [DecidableEq I] (q d : R) (T H : I → J → R) (a b x : I → R)
    (e : I) (v : J → R) (hT : ∀ i j, T i j=v j*(if i=e then 1 else 0)+q*H i j)
    (h : ∀ i, a i=b i+d*x i) (zero : x e=0) (j : J) :
    turn T a j=turn T b j+d*q*turn H x j := by
  unfold turn
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [h,hT]
  split
  · subst i;rw [zero];ring
  · ring

theorem normalize (a b c f x y u v : R)
    (hx : x=b+c*u) (hy : y=a+c*v) (den : b*f=a) :
    y-x*f=c*(v-u*f) := by
  rw [hx,hy,add_mul,den]
  ring

theorem gain (a b c u r : R) (hx : a=b+c*u) (eq : b*r=a) :
    b*(r-1)=c*u := by
  rw [mul_sub,eq,hx,mul_one]
  ring

theorem two_extra (m0 m1 m2 v1 v2 x0 x1 x2 : R)
    (p : m0=x0) (q : m1=x1+v1*x0) (r : m2=x2+v1*x1+v2*x0) :
    x2=m2-v1*m1+(v1^2-v2)*m0 := by rw [p,q,r];ring

#print axioms remove
#print axioms normalize
#print axioms gain
#print axioms two_extra
end Shell182
