import PlaneSplit131
import SpatialTree131
import Jet20_131

namespace FirstSpatial131
open LowerDim131 PlaneSplit131 RodCorrection131
noncomputable section

theorem space18 : spatial 18=1152 := by
  rw [first_spatial 18 (by decide)]
  convert SpatialTree131.physical_stencil using 1

theorem first_gap (n : ℕ) (hn : 18<4*n+10) :
    (∀ k<18,planes n (project (energy k))/3=(CubicBranch130.coeff k:ℝ)) ∧
    (CubicBranch130.coeff 18:ℝ)-planes n (project (energy 18))/3=384 := by
  constructor
  · intro k hk
    rw [exact_below k n (by omega) hk]
    ring
  · have e := split_all 18 n hn
    rw [space18] at e
    linarith only [e]

theorem plane18 (n : ℕ) (hn : 18<4*n+10) :
    planes n (project (energy 18))/3=868 := by
  have h := (first_gap n hn).2
  have row := Jet20_131.true_21 18 (by decide)
  norm_num [Jet20_131.defect] at row
  rw [row] at h
  norm_num at h
  linarith
end
end FirstSpatial131
