import BranchEval132
import BranchSectors132
import RealWalk131

namespace BranchReal132
open BranchAlgebra132 BranchPort132 BranchWiener132 WalkGerm131
open JetDisk130 (radius c)
noncomputable section

theorem remaining_coeff (k : ℕ) : BranchSectors132.rest k =
    RealWalk131.remaining k-8*c (energy limitPort) k := by
  have eqn := BranchSectors132.combined k k (by omega)
  rw [WalkSector131.full] at eqn
  rw [RealWalk131.remaining_coeff]
  unfold c
  linarith only [eqn]

theorem walk_remainder (w : ℝ) (hw : 0≤w) (cold : w≤radius/2) :
    Summable (fun k : ℕ => RealWalk131.remaining k*w^k) := by
  have rpos : 0<radius := by norm_num
  have low : w≤radius := by linarith
  have normed := (absolute_double w hw cold).prod_symm
  have cap := (summable_prod_of_nonneg (f:=fun t : ℕ×ℕ => ‖entry w t.2 t.1‖)
    (fun _ => norm_nonneg _)).mp normed
  have paths : Summable (fun k => DirectedSector131.contribution k*w^k) := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ cap.2
    intro k
    rw [←columns]
    exact norm_tsum_le_tsum_norm (cap.1 k)
  have allCoeffs := LimitWall130.absolute rpos
    (LimitWall130.budget_limit (LexStable130.stable_map CubicBranch130.stable (Int.cast (R:=ℝ)))
      (fun n => LexThermo130.budget (CubicBranch130.boxes n))) w ((abs_of_nonneg hw).trans_le low)
  simp_rw [RealWalk131.remaining_coeff,sub_mul,mul_assoc]
  exact (allCoeffs.of_norm.mul_left (3:ℝ)).sub paths

theorem remainder (w : ℝ) (hw : 0<w) (cold : w≤radius/2) :
    HasSum (fun k : ℕ => BranchSectors132.rest k*w^k)
      ((∑' k : ℕ,RealWalk131.remaining k*w^k)-8*TreeEnergy132.formula w (TreeRealRatio132.portLimit w)) := by
  have low : w≤radius := by linarith
  have sums := ((absolute BranchEval132.good_energy ((abs_of_pos hw).trans_le low)).of_norm.hasSum).mul_left (8:ℝ)
  have eqn := (walk_remainder w hw.le cold).hasSum.sub sums
  rw [←BranchEval132.energy_value w hw low]
  simpa only [remaining_coeff,sub_mul,mul_assoc,val] using eqn

theorem absolute_remainder (w : ℝ) (hw : 0 < w) (cold : w≤radius/2) :
    Summable (fun k : ℕ => |BranchSectors132.rest k*w^k|) :=
  (remainder w hw cold).summable.abs

/-- The exact bulk energy splits into the monotone walks, eight orientations of straight-arm
tripods, and the convergent series of all remaining catalogue shapes. -/
theorem physical (K : ℝ) (cold : Real.exp (-2*K)≤radius/2) :
    let w:=Real.exp (-2*K)
    3*(1-FreeState105.correlation K 1)=
      2*w*deriv (fun z => Real.log (WalkProductDerivative131.product z)) w+
      8*TreeEnergy132.formula w (TreeRealRatio132.portLimit w)+
      ∑' k : ℕ,BranchSectors132.rest k*w^k := by
  dsimp only
  rw [(remainder _ (Real.exp_pos _) cold).tsum_eq]
  have eqn := RealWalk131.product_reduction K cold
  dsimp only at eqn
  linarith only [eqn]

#print axioms physical
#print axioms remainder
#print axioms absolute_remainder
end
end BranchReal132
