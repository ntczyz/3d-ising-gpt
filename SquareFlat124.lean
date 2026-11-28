import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace SquareFlat124
-- Clear the common denominator N of the planar expectations first.
theorem flat_direction (x y : ℝ) :
    let n := 1+x^2*y^2
    let a := x*(1+y^2)
    let b := y*(1+x^2)
    let c := 2*x*y
    let k := x^2+y^2
    let u := x*(1-y^2)
    let v := y*(1-x^2)
    (k*n-a^2)*u-(c*n-a*b)*v=0 ∧
    (c*n-a*b)*u-(k*n-b^2)*v=0 ∧
    (b*n-a*c)*u-(a*n-b*c)*v=0 ∧
    a*u-b*v=(x^2-y^2)*n ∧ k*n-a^2=v^2 := by
  dsimp
  repeat' apply And.intro
  all_goals ring

-- Two degenerate poles leave a factor (Y-h) outside the moving quartic.
theorem fixed_factor (Y h k P N : ℝ) :
    (Y^2-h^2-Y*k+2*h)*((Y-h)*P)-(Y^2-h^2)*N =
      (Y-h)*((Y^2-h^2-Y*k+2*h)*P-(Y+h)*N) := by ring

-- Local expansion at the top simple pole after removing its singular factor.
theorem pole_speed {rho h mass drift : ℝ} (order : 0<h ∧ h<rho) (positive : 0<mass)
    (balance : drift*rho=mass*(rho^2-h^2)) : 0<drift := by
  have hp : 0<rho^2-h^2 := by nlinarith [mul_pos (sub_pos.mpr order.2) (add_pos order.1 (order.1.trans order.2))]
  by_contra! hn
  nlinarith only [balance,mul_pos positive hp,mul_nonpos_of_nonpos_of_nonneg hn (order.1.trans order.2).le]

-- Outside a pole the change of the secular sum has a fixed sign.
theorem parameter_comparison {y h k l : ℝ} (hh : 0<h) (hy : h<y) (hlt : k<l) :
    (y*k-2*h)/(y^2-h^2)<(y*l-2*h)/(y^2-h^2) := by
  have d : 0<y^2-h^2 := by nlinarith [mul_pos (sub_pos.mpr hy) (add_pos hh (hh.trans hy))]
  apply (div_lt_div_right d).mpr
  nlinarith only [mul_pos (hh.trans hy) (sub_pos.mpr hlt)]

-- For a positive transfer operator, the odd-sector estimate on the two opposite
-- products uses vertical distances n,n or n-1,n+1, hence the same exponent.
theorem paired_decay (r : ℝ) (k : ℕ) :
    r^(k+1)*r^(k+1)=r^(2*(k+1)) ∧ r^k*r^(k+2)=r^(2*(k+1)) := by
  constructor <;> rw [←pow_add] <;> congr 1 <;> omega

end SquareFlat124

