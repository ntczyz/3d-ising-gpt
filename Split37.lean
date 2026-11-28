import Bands34
namespace Split37
noncomputable def U (x z : ℝ) := 1-x*z
noncomputable def A (x : ℝ) := 8/(1+x)
noncomputable def C (x : ℝ) := 232*x/(1+x)^2
noncomputable def mu (x : ℝ) := 1-9*x
noncomputable def vv (x : ℝ) := 4*x*(1+x)
noncomputable def a1 (x : ℝ) := 8*(42*x^2+16*x+3)/(x*(1+x)^2)
noncomputable def a2 (x : ℝ) := -8*(17*x+7)/(x*(1+x))
noncomputable def a3 (x : ℝ) := 32/x
-- Coefficient of epsilon=t² after factoring out t⁴ from the visible endpoint weight.
theorem double_residue (x z : ℝ) (hx : 0<x) :
    C x*(U x z)^2+A x*mu x*z*U x z+A x*vv x*z^2 =
    a1 x*(U x z)^2+a2 x*U x z+a3 x := by
  unfold C U A mu vv a1 a2 a3
  field_simp [ne_of_gt hx,show (1+x:ℝ)≠0 by linarith]
  ring
-- The two-coordinate resolvent has numerator K and determinant K²-v²z²t².
theorem adjugate (K z t x a b : ℝ) :
    K*(K*a-2*x*t*z*b)+(2*x*t*z)*(K*b-2*(1+x)*t*z*a)
      =(K^2-vv x*z^2*t^2)*a := by unfold vv; ring
-- Formal quotient jet: if L and F are degree-zero and degree-one coefficients of
-- the rational readout, matching them after multiplying by the denominator suffices.
theorem jet (u a c m z v : ℝ) (hu : u≠0) :
    (c/u+a*m*z/u^2+a*v*z^2/u^3)*u^2+(a/u)*(-2*u*m*z-v*z^2)
    =c*u-a*m*z := by field_simp; ring
theorem one_mode_fails (x b c : ℝ) (hx : 0<x) :
    ¬ (∀ z, b*(U x z)^2+c*z*(U x z)=a1 x*(U x z)^2+a2 x*U x z+a3 x) := by
  intro h
  have e:=h (1/x)
  have z : U x (1/x)=0 := by unfold U; field_simp
  rw [z] at e
  simp [a3,ne_of_gt hx] at e
  exact (ne_of_gt (div_pos (by norm_num) hx)) e.symm
end Split37

