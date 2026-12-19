import Asano192

/-! Add a ferromagnetic bond to the two specified spin coordinates.
The two applications of contraction identify its two endpoint copies. -/
namespace Insert192
open Asano192
noncomputable section
theorem join (a b c d : ℂ) (h : safe a b c d) (q : ℝ) (p : 0≤q) (k : q≤1) :
    safe a (q*b) (q*c) d := by
  intro x y hx hy
  have first (v w : ℂ) (hv : inside v) (hw : inside w) :
      (a+c*v)*(1+q*w)+(b+d*v)*(q+w)*x ≠ 0 := by
    apply contract ((a+c*v)*(1+q*w)) ((b+d*v)*(1+q*w)) ((a+c*v)*(q+w))
      ((b+d*v)*(q+w)) _ x hx
    intro i j hi hj
    have h0 := mul_ne_zero (h i v hi hv) (edge q p k j w hj hw)
    intro e
    apply h0
    linear_combination e
  have g : safe (a+q*b*x) (c+q*d*x) (q*a+b*x) (q*c+d*x) := by
    intro v w hv hw e
    apply first v w hv hw
    linear_combination e
  intro e
  apply contract _ _ _ _ g y hy
  linear_combination e

#print axioms join
end
end Insert192
