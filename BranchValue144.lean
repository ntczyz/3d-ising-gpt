import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace BranchValue144

open scoped BigOperators

/-- For an exact solution minus a trial solution, a certified row sum and
    a certified residual bound control every coordinate. -/
theorem finiteResidual {n : ℕ} (A : Fin n → Fin n → ℝ) (e : Fin n → ℝ)
    (i : Fin n) (q r : ℝ) (hq : q < 1)
    (hmax : ∀ j, |e j| ≤ |e i|)
    (hrow : (∑ j, |A i j|) ≤ q)
    (hres : |e i - ∑ j, A i j * e j| ≤ r) :
    ∀ j, |e j| ≤ r / (1-q) := by
  have h :
      |∑ j, A i j * e j| ≤ q * |e i| := calc
    |∑ j, A i j * e j| ≤ ∑ j, |A i j * e j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A i j| * |e i| := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hmax j) (abs_nonneg _)
    _ = (∑ j, |A i j|) * |e i| := (Finset.sum_mul ..).symm
    _ ≤ q * |e i| := mul_le_mul_of_nonneg_right hrow (abs_nonneg _)
  have tri := abs_add (e i - ∑ j, A i j * e j) (∑ j, A i j * e j)
  rw [sub_add_cancel] at tri
  intro j
  apply le_trans (hmax j)
  apply (le_div_iff (sub_pos.mpr hq)).mpr
  linarith

/-- The three N=48 dot products are in units of 10⁻⁴⁵. Outward rounding
    each dot product separately still certifies a positive combination. -/
theorem scaledObservable48 (x y z : ℝ)
    (hx₁ : 145635940261936052379504212194308328862 ≤ x)
    (hx₂ : x ≤ 145635940261936052379504212194308328863)
    (hy₁ : 145616866014455302947810422367722797623 ≤ y)
    (hy₂ : y ≤ 145616866014455302947810422367722797624)
    (hz₁ : 401247937918276082409182081399538906 ≤ z)
    (hz₂ : z ≤ 401247937918276082409182081399538907) :
    let s : ℝ := (109/500)^2
    124599776386505140994986181011110481390 ≤ 50*s*x-32*s*y-12*s^2*z ∧
      50*s*x-32*s*y-12*s^2*z ≤ 124599776386505140994986181011110481395 := by
  dsimp
  constructor <;> linarith

#print axioms finiteResidual
#print axioms scaledObservable48

end BranchValue144
