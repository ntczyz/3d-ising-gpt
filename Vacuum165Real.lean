import Vacuum165Chart
import Mathlib.Data.Complex.Exponential
import Mathlib.Tactic.FieldSimp
open Gate165 Classical Real
noncomputable section
namespace Vacuum165

def h (t : ℝ) := (1-t^2)/(1+t^2)
def u (t : ℝ) := 2*t^2/(1+t^2)

theorem finite (K : ℝ) :
    0 < extension 1 (tanh K) (nilState Port) ∧
    0 < extension (-1) (tanh K) (nilState Port) := by
  constructor
  · have a : 0 < scale (tanh K) := by unfold scale; positivity
    linarith [plus_bound (tanh K)]
  · apply minus_open
    rw [tanh_eq_sinh_div_cosh,div_pow,div_lt_iff (by positivity)]
    linarith [cosh_sq_sub_sinh_sq K]

theorem pos_coord (t : ℝ) :
    extension 1 t (nilState Port) = scale t * (h t ^ 2 + 2*u t ^ 2) := by
  rw [vac_plus,pos0,scale,h,u]
  field_simp
  ring

theorem neg_coord (t : ℝ) :
    extension (-1) t (nilState Port) = scale t * h t ^ 2 * (1+u t ^ 2) := by
  rw [vac_minus,neg0,scale,h,u]
  field_simp
  ring

theorem physical29 (t : ℝ) : cube t anchor = scale t * (2*t*u t) := by
  rw [choose t anchor (low_anchor.trans high_anchor.symm),low_anchor,pivot_minus,neg29,scale,u]
  have a : 1+t^2 ≠ 0 := by positivity
  field_simp
  ring

#print axioms finite
#print axioms pos_coord
#print axioms neg_coord
#print axioms physical29
end Vacuum165
