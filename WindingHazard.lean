import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace WindingHazard
open scoped BigOperators

-- z_j is the probability of passing the first j seam-edge checks.
theorem first_failure (z h : ℕ → ℝ) (start : z 0=1)
    (step : ∀ j, z (j+1)=z j*(1-h j)) (safe : ∀ j, h j<1) (m : ℕ) :
    0<z m ∧ -Real.log (z m) = ∑ j ∈ Finset.range m, -Real.log (1-h j) := by
  induction m with
  | zero => simp [start]
  | succ m ih =>
    have hm := sub_pos.mpr (safe m)
    rw [step, Finset.sum_range_succ, Real.log_mul ih.1.ne' hm.ne', neg_add, ih.2]
    exact ⟨mul_pos ih.1 hm,rfl⟩

theorem loss_bounds (h p : ℝ) (lo : 0≤h) (hi : h≤p) (strict : p<1) :
    h ≤ -Real.log (1-h) ∧ -Real.log (1-h) ≤ h/(1-p) := by
  have hh : 0<1-h := by linarith
  have hp : 0<1-p := by linarith
  constructor
  · linarith [Real.log_le_sub_one_of_pos hh]
  · have a := Real.log_le_sub_one_of_pos (inv_pos.mpr hh)
    rw [Real.log_inv] at a
    calc -Real.log (1-h) ≤ (1-h)⁻¹-1 := a
         _ = h/(1-h) := by field_simp
         _ ≤ h/(1-p) := div_le_div_of_nonneg_left lo hp (by linarith)

theorem survival_cost (z h : ℕ → ℝ) (p : ℝ) (m : ℕ)
    (start : z 0=1) (step : ∀ j, z (j+1)=z j*(1-h j))
    (lo : ∀ j, 0≤h j) (hi : ∀ j, h j≤p) (strict : p<1) :
    (∑ j ∈ Finset.range m, h j) ≤ -Real.log (z m) ∧
    -Real.log (z m) ≤ (∑ j ∈ Finset.range m, h j)/(1-p) := by
  rw [(first_failure z h start step (fun j => lt_of_le_of_lt (hi j) strict) m).2]
  constructor
  · exact Finset.sum_le_sum (fun j _ => (loss_bounds _ _ (lo j) (hi j) strict).1)
  · rw [Finset.sum_div]
    exact Finset.sum_le_sum (fun j _ => (loss_bounds _ _ (lo j) (hi j) strict).2)

-- Forbid prior odd cycles: removing an open edge still gives an allowed
-- state. Its open weight is at most w times the closed weight.
theorem conditional_edge (a b w : ℝ) (mass : 0<a+b) (hw : 0≤w) (odds : a≤w*b) :
    a/(a+b) ≤ w/(1+w) := by
  apply (div_le_div_iff mass (by linarith : 0<1+w)).2
  linarith

-- Resumming overlapping windings on a two-terminal theta graph.
-- A path with bonds t_i has effective transmission prod_i t_i.
noncomputable def avgSpin (f : ℝ → ℝ) := (f 1+f (-1))/2
theorem series (u v a b : ℝ) :
    avgSpin (fun x => (1+u*a*x)*(1+v*x*b)) = 1+u*v*a*b := by
  unfold avgSpin; ring
theorem parallel_channels (u v x : ℝ) (spin : x^2=1) :
    (1+u*x)*(1+v*x) = 1+u*v+(u+v)*x := by
  calc _ = 1+u*v*x^2+(u+v)*x := by ring
       _ = _ := by rw [spin]; ring

-- u and v are the paths that preserve the sheet; w exchanges it.
noncomputable def thetaCover (u v w : ℝ) := avgSpin fun a => avgSpin fun b =>
  avgSpin fun c => avgSpin fun d =>
  (1+u*a*b)*(1+v*a*b)*(1+u*c*d)*(1+v*c*d)*(1+w*a*d)*(1+w*c*b)
theorem theta_twisted (u v w : ℝ) :
    thetaCover u v w = (1+u*v)^2+((u+v)*w)^2 := by
  unfold thetaCover avgSpin; ring
theorem theta_split (u v w : ℝ) :
    (avgSpin (fun a => avgSpin (fun b => (1+u*a*b)*(1+v*a*b)*(1+w*a*b))))^2
      - thetaCover u v w = 2*(1+u*v)*(u+v)*w := by
  rw [theta_twisted]; unfold avgSpin; ring

-- Several paths of different lengths keep their temperature dependence.
-- This ratio is for normalized partition functions; common factors cancel.
theorem theta_ratio (u v w : ℝ) (pos : 0<1+u*v) :
    (1+u*v+(u+v)*w)^2 / thetaCover u v w =
    (1+(u+v)*w/(1+u*v))^2 / (1+(((u+v)*w)/(1+u*v))^2) := by
  rw [theta_twisted]
  field_simp

#print axioms survival_cost
#print axioms theta_ratio
end WindingHazard
