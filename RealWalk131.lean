import RodValue131
import WalkGerm131
import WalkProductDerivative131

namespace RealWalk131
open scoped BigOperators
open WalkEnergy131 WalkGerm131 DirectedSector131
noncomputable section

def energy (w : ℝ) := 2*mean w 1+∑' n : ℕ,(3:ℝ)^(n+1)*shiftGain w n

theorem logarithmic (w : ℝ) (hw : 0<w) (warm : w<1) :
    energy w=2*w*deriv (fun z => Real.log (WalkProductDerivative131.product z)) w :=
  (WalkProductDerivative131.physical_energy w hw warm).symm

theorem head (w : ℝ) (hw : 0≤w) : evaluated w 0=2*mean w 1 := by
  simp [evaluated,pieces,CubeEstimate131.linear,RodValue131.exact_mean w 1 hw]

theorem next (w : ℝ) (hw : 0<w) (n : ℕ) :
    evaluated w (n+1)=(3:ℝ)^(n+1)*shiftGain w n := by
  rw [true_rods _ _ hw]
  simp only [evaluated,pieces,CubeEstimate131.linear,RodValue131.exact_mean _ _ hw.le]
  ring

theorem at_low_temperature (w : ℝ) (hw : 0<w) (cold : w≤JetDisk130.radius/2) :
    energy w=∑' k : ℕ,contribution k*w^k := by
  rw [←real_germ w hw.le cold]
  have hn : w≤1 := by norm_num [JetDisk130.radius] at cold; linarith
  have summ : Summable (fun n : ℕ => (3:ℝ)^(n+1)*shiftGain w n) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using WalkEnergy131.absolute w hw hn
  have full : Summable (evaluated w) := (summable_nat_add_iff (f:=evaluated w) 1).mp
    (show Summable (fun n => evaluated w (n+1)) by simpa only [next w hw] using summ)
  rw [tsum_eq_zero_add full]
  simp only [head _ hw.le,next w hw,energy]

def remaining (k : ℕ) := ∑ s∈Catalogue131.catalog k \ sector k,Orbit131.weight k s

theorem remaining_coeff (k : ℕ) :
    remaining k=3*(CubicBranch130.coeff k:ℝ)-contribution k := by
  have h:=decompose k
  unfold remaining
  linarith only [h]

/-- The omitted term has exactly the nonselected shapes as its coefficients. -/
theorem cubic (K : ℝ) (cold : Real.exp (-2*K)≤JetDisk130.radius/2) :
    let w:=Real.exp (-2*K)
    3*(1-FreeState105.correlation K 1)=energy w+∑' k : ℕ,remaining k*w^k := by
  let w:=Real.exp (-2*K)
  have hw : 0<w := Real.exp_pos _
  have rpos : 0<JetDisk130.radius := by norm_num
  have low : w<JetDisk130.radius := by change w≤_/2 at cold; linarith
  have normed := (absolute_double w hw.le cold).prod_symm
  have cap := (summable_prod_of_nonneg (f:=fun t : ℕ×ℕ => ‖entry w t.2 t.1‖) (fun _ => norm_nonneg _)).mp normed
  have paths : Summable (fun k => contribution k*w^k) := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ cap.2
    intro k
    rw [←columns]
    exact norm_tsum_le_tsum_norm (cap.1 k)
  have allCoeffs := LimitWall130.absolute rpos
    (LimitWall130.budget_limit (LexStable130.stable_map CubicBranch130.stable (Int.cast (R:=ℝ)))
      (fun n => LexThermo130.budget (CubicBranch130.boxes n))) w ((abs_of_pos hw).trans_le low.le)
  have rem := (allCoeffs.of_norm.mul_left (3:ℝ)).hasSum.sub paths.hasSum
  have eqn := rem.tsum_eq
  simp only [tsum_mul_left] at eqn
  dsimp only
  rw [CubicBranch130.cubic_ising K low,at_low_temperature _ hw cold]
  change 3*(1-(1-∑' k : ℕ,(CubicBranch130.coeff k:ℝ)*w^k)) =
    (∑' k : ℕ,contribution k*w^k)+∑' k : ℕ,remaining k*w^k
  simp_rw [remaining_coeff,sub_mul,mul_assoc]
  rw [eqn]; ring

theorem product_reduction (K : ℝ) (cold : Real.exp (-2*K)≤JetDisk130.radius/2) :
    let w:=Real.exp (-2*K)
    3*(1-FreeState105.correlation K 1)=
      2*w*deriv (fun z => Real.log (WalkProductDerivative131.product z)) w+
        ∑' k : ℕ,remaining k*w^k := by
  have hw : Real.exp (-2*K)<1 :=
    lt_of_le_of_lt cold (by norm_num [JetDisk130.radius] : JetDisk130.radius/2 < 1)
  exact (cubic K cold).trans (by rw [logarithmic _ (Real.exp_pos _) hw])
end
end RealWalk131
