import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace OctaSurface23
-- A generic shifted lattice point avoids every sign plane. In one octant,
-- the three dominant-coordinate pieces are octahedral corners; the remaining
-- triangle-inequality region is the tetrahedron.
theorem octant (x y z : ℤ) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (h : x≠y+z ∧ y≠x+z ∧ z≠x+y) :
    (x>y+z ∧ ¬y>x+z ∧ ¬z>x+y) ∨ (y>x+z ∧ ¬x>y+z ∧ ¬z>x+y) ∨
    (z>x+y ∧ ¬x>y+z ∧ ¬y>x+z) ∨ (x<y+z ∧ y<x+z ∧ z<x+y) := by omega
theorem barycentric (a b c d r : ℤ) (hb : 0<b) (hc : 0<c)
    (hd : 0<d) (hs : a+b+c+d=4*r) : a>2*r → b<2*r ∧ c<2*r ∧ d<2*r := by omega
-- The two defects are divided by R², so doubling introduces a factor of four.
theorem modes (o t o' t' g h : ℝ)
    (a : 4*o'=6*o+8*t-g) (b : 4*t'=o+4*t-h) :
    4*(o'+2*t')=8*(o+2*t)-(g+2*h) ∧
    4*(o'-4*t')=2*(o-4*t)-(g-4*h) := by
  constructor <;> linarith
theorem recover (o t : ℝ) : (2*(o+2*t)+(o-4*t))/3=o := by ring
theorem sheared (p h c q K n V : ℝ) (hv : 0<V) (hp : V*p≤h+3*V*K*c)
    (half : h+3*(V-n)*K*c≤V*q) (hk : 0≤K) (hn : 0≤n) (hc : c≤1) :
    p-q≤3*K*n/V := by
  apply (le_div_iff hv).2
  nlinarith [mul_nonneg (mul_nonneg hk hn) (sub_nonneg.mpr hc)]
theorem cancel (p a r e f q q' : ℝ) (hr : 0<r)
    (h : q=p-a/r+e/r) (hh : q'=p-a/(2*r)+f/(2*r)) :
    r*(2*q'-q-p)=f-e := by
  rw [h,hh]
  field_simp [hr.ne']
  ring
end OctaSurface23
