import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace ThreeArm126
-- Homogeneous t, real free initial arm mean r=t.
noncomputable def update (t r : ℝ) (b : Bool) :=
  if b then (t+t*r)/(1+t^2*r) else (t-t*r)/(1-t^2*r)

theorem fork_bounds (t r : ℝ) (ht : 0<t) (hT : t<1) (hr : 0<r) (hR : r<1) :
    0 < update t r false ∧ update t r false < t ∧
    t < update t r true ∧ update t r true < 1 := by
  have hsq : 0 < 1-t^2 := by nlinarith [mul_pos (sub_pos.mpr hT) (show 0<1+t by linarith)]
  have a : 0 < 1-t^2*r := by nlinarith [mul_pos hsq hr]
  have b : 0 < 1+t^2*r := by positivity
  have cross := mul_pos (mul_pos ht hr) hsq
  have upper := mul_pos (sub_pos.mpr hT) (show 0<1-t*r by nlinarith [mul_pos ht (sub_pos.mpr hR)])
  simp only [update, Bool.false_eq_true,if_false,if_true]
  exact ⟨div_pos (by nlinarith [mul_pos ht (sub_pos.mpr hR)]) a,
    (div_lt_iff a).2 (by nlinarith), (lt_div_iff b).2 (by nlinarith),
    (div_lt_iff b).2 (by nlinarith)⟩

theorem mobius_inj (t e u v : ℝ) (h : t*e*(1-t^2) ≠ 0)
    (hu : 1+t^2*e*u ≠ 0) (hv : 1+t^2*e*v ≠ 0)
    (eqn : (t+t*e*u)/(1+t^2*e*u)=(t+t*e*v)/(1+t^2*e*v)) : u=v := by
  have c := (div_eq_div_iff hu hv).mp eqn
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (_ : (t*e*(1-t^2))*(u-v)=0)).resolve_left h
  linear_combination c

-- For 3 arms a one-step normalized first moment identifies the missing 3rd.
theorem reconstruct (x w v m y A Z : ℝ)
    (eqn : y*(Z+v*w^3*x^3*m)=A+v*w^3*x^2*m) :
    v*w^3*x^2*(1-x*y)*m=y*Z-A := by linear_combination -eqn
end ThreeArm126

