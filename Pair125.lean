import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
namespace Pair125
-- The target orbits in order: all equal, horizontal stripes, vertical stripes, checkerboard, one minority.
def orbit (s : Nat) :=
 if s=0 ∨ s=15 then 0 else if s=5 ∨ s=10 then 1 else if s=3 ∨ s=12 then 2
 else if s=6 ∨ s=9 then 3 else 4
def plus (s : Nat) (e : Nat × Nat) := if s.testBit e.1 != s.testBit e.2 then 1 else 0
def h1 (s : Nat) := plus s (0,1)+plus s (2,3)
def h2 (s : Nat) := plus s (0,2)+plus s (1,3)
def profile (s t k : Nat) := ((List.range 16).filter fun i =>
 orbit i==t && ((List.range 4).filter (s ^^^ i).testBit).length==k).length
def expected (s t : Nat) : List Nat :=
 if s=4 then (if t=4 then [1,0,6,0,1] else [0,1,0,1,0])
 else (if t=4 then [0,4,0,4,0] else if s=t then [1,0,0,0,1] else [0,0,2,0,0])
theorem physical_rows :
 (List.range 16).all (fun s => (h1 s,h2 s)==
   ([(0,0),(2,0),(0,2),(2,2),(1,1)] : List (Nat × Nat)).getD (orbit s) (3,3)
   && (List.range 5).all (fun j =>
     (List.range 5).map (profile s j) == expected (orbit s) j))=true := by native_decide

section
variable {R : Type*} [CommRing R]
def D (p a b c d : R) := (p-a)*(p-b)*(p-c)*(p-d)
def Z (p k a b c d : R) :=
 a*(p-k*b)*(p-k*c)*(p-k*d)+b*(p-k*a)*(p-k*c)*(p-k*d)+
 c*(p-k*a)*(p-k*b)*(p-k*d)+d*(p-k*a)*(p-k*b)*(p-k*c)
-- A complete denominator-free elimination of the first four eigenequations.
theorem four_rows (p k a b c d f A B C V : R)
 (ha : (p-k*a)*A=f) (hb : (p-k*b)*B=f) (hc : (p-k*c)*C=f) (hd : (p-k*d)*V=f) :
 (a*A+b*B+c*C+d*V)*D p (k*a) (k*b) (k*c) (k*d)=f*Z p k a b c d := by
 unfold D Z
 linear_combination a*(p-k*b)*(p-k*c)*(p-k*d)*ha+b*(p-k*a)*(p-k*c)*(p-k*d)*hb+
  c*(p-k*a)*(p-k*b)*(p-k*d)*hc+d*(p-k*a)*(p-k*b)*(p-k*c)*hd
-- With k=(1−q²)², b=2q², c=q(1+q²), the last row couples through b(p+kh).
theorem last_row (q h p t v : R)
  (hv : (p-(1+6*q^2+q^4)*h)*v=q*(1+q^2)*t) :
 (p-(1+6*q^2+q^4)*h)*(2*q^2*t+4*q*(1+q^2)*h*v)=2*q^2*(p+(1-q^2)^2*h)*t := by
 linear_combination 4*q*(1+q^2)*h*hv
theorem combine_rows (p d b s f D' Z' : R)
  (first : s*D'=f*Z') (last : (p-d)*f=b*s) :
 f*((p-d)*D'-b*Z')=0 := by linear_combination D'*last + b*first
-- Reciprocity can be seen already in the two pairs of transverse diagonal weights.
theorem first_product (p k a b : R) :
 D p k (k*a^2) (k*b^2) (k*(a*b)^2)=
 ((p^2+(k*(a*b))^2)-k*(1+(a*b)^2)*p)*
 ((p^2+(k*(a*b))^2)-k*(a^2+b^2)*p) := by unfold D; ring
theorem first_sum (p k a b : R) :
 Z p k 1 (a^2) (b^2) ((a*b)^2)=
 ((1+(a*b)^2)*p-2*k*(a*b)^2)*((p^2+(k*(a*b))^2)-k*(a^2+b^2)*p)+
 ((a^2+b^2)*p-2*k*(a*b)^2)*((p^2+(k*(a*b))^2)-k*(1+(a*b)^2)*p) := by unfold Z; ring
theorem factor (p k b h U V : R) :
 let r:=k*h
 let y:=p^2+r^2
 let S:=(k+b)*(U+V)+4*b*h
 let P:=k*(k+2*b)*U*V+2*b*k*h*(U+V)
 (p-(k+4*b)*h)*(y-k*U*p)*(y-k*V*p)-
 b*(p+r)*((U*p-2*k*h^2)*(y-k*V*p)+(V*p-2*k*h^2)*(y-k*U*p))=
 (p-r)*(y^2-S*p*y+P*p^2) := by dsimp; ring
-- Four-point k is a scalar shift of the 2×2 reduced matrix. It cancels from the discriminant.
theorem splitting (z k c : R) :
 let S:=1+(2+4*k)*z+z^2
 let P:=z*(((1+k)^2-4*c^2)*(1+z)^2+(1-k^2)*(1-z)^2)
 S^2-4*P=(1-z)^4+16*c^2*z*(1+z)^2 := by dsimp; ring
theorem effective_two_by_two (X w k c : R) :
 let z:=w^2
 let S:=1+(2+4*k)*z+z^2
 let P:=z*(((1+k)^2-4*c^2)*(1+z)^2+(1-k^2)*(1-z)^2)
 (X-(1+z^2+2*k*z))*(X-(2*z+2*k*z))-(2*c*w*(1+z))^2=X^2-S*X+P := by dsimp; ring
end

section
variable {F : Type*} [Field F]
theorem pair_from_factor (p r S P : F) (hp : p≠0) (hr : p≠r)
 (eq : (p-r)*((p^2+r^2)^2-S*p*(p^2+r^2)+P*p^2)=0) :
 (p+r^2/p)^2-S*(p+r^2/p)+P=0 := by
 have h:=(mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hr)
 rw [show p+r^2/p=(p^2+r^2)/p by field_simp; ring]
 field_simp [hp]
 linear_combination p*h
-- Match the 124th-round high-temperature normalization; kl is the algebraic square-lattice four-point function.
-- The transverse change uses a=(1−x)/(1+x), b=(1−y)/(1+y).
-- U,V below are the numerator polynomials of 1+(ab)², a²+b².
theorem transverse_data (x y : F) :
 let U:=(1+x)^2*(1+y)^2+(1-x)^2*(1-y)^2
 let V:=(1-x)^2*(1+y)^2+(1+x)^2*(1-y)^2
 U+V+4*(1-x^2)*(1-y^2)=8*(1+x^2*y^2) ∧
 U-V=16*x*y ∧ (1-x^2)*(1-y^2)=(1+x^2*y^2)-(x^2+y^2) := by
 dsimp
 constructor
 · ring
 constructor <;> ring
theorem axis_data (q : F) (hn : 1+q≠0) :
 let w:=(1-q)/(1+q)
 (1+q)^4*(1+6*w^2+w^4)=8*(1+q^4) ∧
 (1+q)^4*w^2=(1-q^2)^2 ∧
 (1+q)^4*w*(1+w^2)=2*(1-q^4) ∧
 (1+q)^4*w*(1-w^2)=4*q*(1-q^2) := by
 dsimp
 constructor
 · field_simp [hn]; ring
 constructor
 · field_simp [hn]; ring
 constructor <;> field_simp [hn] <;> ring
theorem normalized_traces (z k c h u v : F)
 (hh : h=1-k) (hs : u+v=2-h) (hd : u-v=2*c) :
 (1+6*z+z^2)-4*h*z=1+(2+4*k)*z+z^2 ∧
 z*(4*u*v*(1+z)^2+(2*h-h^2)*(1-z)^2)=
 z*(((1+k)^2-4*c^2)*(1+z)^2+(1-k^2)*(1-z)^2) := by
 constructor
 · rw [hh]; ring
 · have huv : 4*u*v=(1+k)^2-4*c^2 := by
    calc
     _ = (u+v)^2-(u-v)^2 := by ring
     _ = _ := by rw [hs,hd,hh]; ring
   rw [huv,hh]; ring
end
-- At x=1/2,y=1/3,w=1/2 the rational discriminant numerator has 13-adic valuation one.
theorem generic_witness :
 let k:ℚ:=13/37
 let c:ℚ:=12/37
 let z:ℚ:=1/4
 (1+(2+4*k)*z+z^2)^2-4*z*(((1+k)^2-4*c^2)*(1+z)^2+(1-k^2)*(1-z)^2)=341289/592^2 ∧
 (341289:ℕ)%13=0 ∧ (341289:ℕ)%(13^2)≠0 := by norm_num
end Pair125



