import PrefixRev229Radial
open Cubic Cubic.FieldPatch Cubic.Lower ColumnAudit Filter Topology
noncomputable section
namespace Rev229

variable {U h : ℝ} {R : ℕ}

theorem fromRows {N : ℕ} [NeZero N] (one : 1 ≤ U) (a : CoverAt U R)
    (hh : 0 < h) (hN : 2*R+1 < N) (o : Site N) :
    Plus.mean ∅ onset h o ≤ Plus.central onset 0 R + 2*h*((234*(R:ℝ)+1)*U^2) := by
  let g (v : Site N) := if v ∈ disk o R then (0:ℝ) else h
  have hg := off_field (grid_nn onset_pos.le) (center_disk o R) g (fun v hv => if_pos hv)
  rw [disk_predict hN] at hg
  rw [uniform_mean]
  refine (change_inside (grid_nn onset_pos.le) hh (disk o R) g
    (fun v hv => if_neg hv) (fun v hv => (if_pos hv).ge) o).trans (add_le_add hg ?_)
  exact mul_le_mul_of_nonneg_left (fullDisc one a hN o) (by positivity)

theorem rowPressure (one : 1 ≤ U) (a : CoverAt U R) (hh : 0 < h) :
    gain onset h ≤ h*(Plus.central onset 0 R + 2*h*((234*(R:ℝ)+1)*U^2)) := by
  unfold gain
  rw [mul_comm h]
  refine le_of_tendsto ((field_pressure_limit h onset_pos.le).sub (field_pressure_limit 0 onset_pos.le)) ?_
  filter_upwards [eventually_gt_atTop (2*R+1)] with N hN
  let : NeZero N := ⟨by omega⟩
  exact Plus.pressure_upper hh (fromRows one a hh hN)

theorem radialMagnet (one : 1 ≤ U) (a : CoverAt U R) (hh : 0 < h) :
    rightMag onset h ≤ 2*Plus.central onset 0 R + 8*h*((234*(R:ℝ)+1)*U^2) := by
  have x := rightDeriv_le_twice_secant (field_convex onset_pos.le)
    hh (pressure_gain onset_pos.le hh).le
  have h2 : 0 < 2*h := by positivity
  have v := rowPressure one a h2
  have y := (div_le_iff₀ h2).mpr (v.trans_eq (mul_comm _ _))
  change rightMag onset h ≤ 2 * (gain onset (2*h) / (2*h)) at x
  linarith only [x,y]

#print axioms fromRows
#print axioms rowPressure
#print axioms radialMagnet

end Rev229
