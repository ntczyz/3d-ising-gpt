import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace ColumnKernel117
open Finset BigOperators

-- A new horizontal bond tilts the distribution of the next column.
theorem connected_tilt (m a b e z : ℝ) (h : 1+z*m*a ≠ 0) :
    (b+z*m*e)/(1+z*m*a)-b = z*m*(e-a*b)/(1+z*m*a) := by
  field_simp
  ring

-- The common-noise covariance of two spins at depths h and k.
def green (w : ℝ) : ℕ → ℕ → ℝ
  | 0,_ => 0
  | _+1,0 => 0
  | h+1,k+1 => (1-w^2)*w^(h+k) + green w h k

theorem green_shift (w : ℝ) (h k : ℕ) :
    green w h (h+k) = w^k - w^(h+(h+k)) := by
  induction h with
  | zero => simp [green]
  | succ h ih =>
    rw [show h+1+k = (h+k)+1 by omega,green,ih]
    rw [show h+1+(h+k+1)=(h+(h+k))+2 by omega,pow_add]
    ring

-- Sum over the unbounded next depth, weighted by a geometric trial solution.
theorem geometric_solution (w u s : ℝ) (hw : 0 ≤ w) (hu : 0 ≤ u)
    (hwu : w*u < 1) (root : (u-w)*(1-w*u)=s*(1-w^2)*u) (h : ℕ) :
    HasSum (fun k : ℕ => s*green w h k*u^k) (u^h-w^h) := by
  induction h with
  | zero => simpa [green] using (hasSum_zero : HasSum (fun _ : ℕ => (0:ℝ)) 0)
  | succ h ih =>
    let a := s*(1-w^2)*w^h*u
    have geom := (hasSum_geometric_of_lt_one (mul_nonneg hw hu) hwu).mul_left a
    have both := geom.add (ih.mul_left u)
    have terms : (fun k : ℕ => s*green w (h+1) (k+1)*u^(k+1)) =
        fun k : ℕ => a*(w*u)^k + u*(s*green w h k*u^k) := by
      funext k
      simp only [green,pow_add,mul_pow,pow_succ,a]
      ring
    have shifted : HasSum (fun k : ℕ => s*green w (h+1) (k+1)*u^(k+1))
        (a*(1-w*u)⁻¹+u*(u^h-w^h)) := terms.symm ▸ both
    have ah : a*(1-w*u)⁻¹=(u-w)*w^h := by
      rw [←div_eq_mul_inv]
      apply (div_eq_iff (by linarith : 1-w*u ≠ 0)).2
      dsimp [a]
      linear_combination -(w^h)*root
    apply (hasSum_nat_add_iff' (f := fun k : ℕ => s*green w (h+1) k*u^k) 1).mp
    simpa only [Finset.sum_range_one,green,mul_zero,zero_mul,sub_zero,ah,
      show (u-w)*w^h+u*(u^h-w^h)=u^(h+1)-w^(h+1) by ring] using shifted
theorem closed_quadratic (w u s : ℝ) (h : (u-w)*(1-w*u)=s*(1-w^2)*u)
    (h1 : 1-w*u ≠ 0) (h2 : 1-w^2 ≠ 0) :
    let f := s*w*u/(1-w*u)
    f^2-(1-s)*f+s*w^2/(1-w^2)=0 := by
  dsimp
  field_simp [h1,h2]
  linear_combination (s*w*(w*u-1))*h

end ColumnKernel117


