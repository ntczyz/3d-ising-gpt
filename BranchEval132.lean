import BranchWiener132
import TreeEnergy132

namespace BranchEval132
open BranchWiener132 BranchPort132 BranchAlgebra132 PowerSeries RodBranch131
open JetDisk130 (radius)
noncomputable section

@[simp] theorem good_zero : Good 0 := ⟨0,bzero⟩
@[simp] theorem good_one : Good 1 := ⟨1,bone⟩
@[simp] theorem good_X : Good (X:S) := ⟨_,by simpa using bx 1⟩
@[simp] theorem good_port : Good limitPort := ⟨_,port_bound⟩
@[simp] theorem good_mul {f g : S} (a : Good f) (b : Good g) : Good (f*g) :=
  ⟨_,bmul a.choose_spec b.choose_spec⟩
@[simp] theorem good_add {f g : S} (a : Good f) (b : Good g) : Good (f+g) :=
  ⟨_,badd a.choose_spec b.choose_spec⟩
@[simp] theorem good_sub {f g : S} (a : Good f) (b : Good g) : Good (f-g) :=
  ⟨_,bsub a.choose_spec b.choose_spec⟩
@[simp] theorem good_pow {f : S} (a : Good f) (n : ℕ) : Good (f^n) :=
  ⟨_,bpow a.choose_spec n⟩
theorem good_nat (n : ℕ) : Good (n:S) := by
  induction n with
  | zero => simp
  | succ n ih => simpa only [Nat.cast_succ] using good_add ih good_one
@[simp] theorem good_num (n : ℕ) [n.AtLeastTwo] : Good (OfNat.ofNat n:S) := good_nat n

@[simp] theorem good_lit2 : Good (2 : S) := good_nat 2
@[simp] theorem good_lit3 : Good (3 : S) := good_nat 3
@[simp] theorem good_lit4 : Good (4 : S) := good_nat 4
@[simp] theorem good_lit8 : Good (8 : S) := good_nat 8
@[simp] theorem good_lit12 : Good (12 : S) := good_nat 12

theorem plus_inv {u : S} (small : Bound u (1/2)) (z : constantCoeff ℝ u=0) : Good (1+u)⁻¹ := by
  refine ⟨2,invBound (by simp [z]) ?_⟩
  simpa using bneg small
local notation "d" => limitPort
@[simp] theorem inv1 : Good (1+d^3)⁻¹ :=
  plus_inv (weaken (bpow port_bound 3) (by norm_num)) (by simp [limit_constant])
@[simp] theorem inv2 : Good (1+d^2*X^2)⁻¹ :=
  plus_inv (weaken (bmul (bpow port_bound 2) (bx 2)) (by norm_num [radius])) (by simp)
@[simp] theorem inv3 : Good (1+d*X^4)⁻¹ :=
  plus_inv (weaken (bmul port_bound (bx 4)) (by norm_num [radius])) (by simp)
@[simp] theorem inv4 : Good (1+(X:S)^6)⁻¹ :=
  plus_inv (weaken (bx 6) (by norm_num [radius])) (by simp)
@[simp] theorem good_slope : Good (BranchAlgebra132.slope d) := by simp (config := {maxDischargeDepth := 40}) [BranchAlgebra132.slope]
@[simp] theorem inv_slope : Good (BranchAlgebra132.slope d)⁻¹ := by
  refine ⟨2,invBound (slope_unit _) ?_⟩
  have idn : 1-BranchAlgebra132.slope d=X^4-(X^4*d+X^4*d) := by unfold BranchAlgebra132.slope; ring
  rw [idn]
  exact weaken (bsub (bx 4) (badd (bmul (bx 4) port_bound) (bmul (bx 4) port_bound))) (by norm_num [radius])
@[simp] theorem good_speed : Good (speed d) := by unfold speed; simp (config := {maxDischargeDepth := 40})
@[simp] theorem good_energy : Good (energy d) := by unfold energy; simp (config := {maxDischargeDepth := 40})

theorem eval_pow {w : ℝ} (h : |w|≤radius) {f : S} (g : Good f) (n : ℕ) :
    val w (f^n)=(val w f)^n := by
  induction n with
  | zero => simp [sum_one]
  | succ n ih => rw [pow_succ,sum_mul h (good_pow g _) g,ih,pow_succ]
theorem eval_nat {w : ℝ} (h : |w|≤radius) (n : ℕ) : val w (n:S)=(n:ℝ) := by
  induction n with
  | zero => simp [sum_zero]
  | succ n ih => rw [Nat.cast_succ,sum_add h (good_nat _) good_one,ih,sum_one,Nat.cast_succ]
theorem eval_num {w : ℝ} (h : |w|≤radius) (n : ℕ) [n.AtLeastTwo] :
    val w (OfNat.ofNat n:S)=(OfNat.ofNat n:ℝ) := eval_nat h n

theorem eval_lit2 {w : ℝ} (h : |w|≤radius) : val w (2 : S)=(2 : ℝ) := eval_nat h 2
theorem eval_lit3 {w : ℝ} (h : |w|≤radius) : val w (3 : S)=(3 : ℝ) := eval_nat h 3
theorem eval_lit4 {w : ℝ} (h : |w|≤radius) : val w (4 : S)=(4 : ℝ) := eval_nat h 4
theorem eval_lit8 {w : ℝ} (h : |w|≤radius) : val w (8 : S)=(8 : ℝ) := eval_nat h 8
theorem eval_lit12 {w : ℝ} (h : |w|≤radius) : val w (12 : S)=(12 : ℝ) := eval_nat h 12

theorem val_x (w : ℝ) : val w X=w := by simpa using sum_Xpow w 1

theorem physical_port (w : ℝ) (pos : 0<w) (low : w≤radius) : val w d=TreeRealRatio132.portLimit w := by
  have h := (abs_of_pos pos).trans_le low
  have warm : w<1 := low.trans_lt (by norm_num [radius])
  have real_root := TreeEnergy132.equation w pos warm
  have algebra := congrArg (val w) port_root
  simp only [eqn] at algebra
  simp (config := {maxDischargeDepth := 40}) [val_x,sum_sub h,sum_add h,sum_mul h,sum_Xpow,eval_pow h,sum_one,sum_zero] at algebra
  have bound := abs_le.mp (norm_bound port_bound h)
  have hp := TreeRealRatio132.limit_nonneg w pos.le warm.le
  have w4 : w^4≤radius^4 := pow_le_pow_left pos.le low _
  have positive : 0<1-w^4+w^4*(val w d+TreeRealRatio132.portLimit w) := by
    have t := mul_nonneg (pow_nonneg pos.le 4) (show 0≤val w d+TreeRealRatio132.portLimit w+1/4 by linarith)
    norm_num [radius] at w4
    nlinarith
  have product : (val w d-TreeRealRatio132.portLimit w)*(1-w^4+w^4*(val w d+TreeRealRatio132.portLimit w))=0 := by
    linear_combination algebra-real_root
  exact sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_right positive.ne')

theorem energy_value (w : ℝ) (pos : 0<w) (low : w≤radius) :
    val w (energy d)=TreeEnergy132.formula w (TreeRealRatio132.portLimit w) := by
  have h := (abs_of_pos pos).trans_le low
  have vh : val w (BranchAlgebra132.slope d)=1-w^4+2*w^4*val w d := by
    simp (config := {maxDischargeDepth := 40}) [val_x,BranchAlgebra132.slope,sum_sub h,sum_add h,sum_mul h,sum_Xpow,sum_one,eval_lit2 h, eval_lit3 h, eval_lit4 h, eval_lit8 h, eval_lit12 h]
  have vs : val w (speed d)=TreeEnergy132.velocity w (val w d) := by
    unfold speed TreeEnergy132.velocity
    simp (config := {maxDischargeDepth := 40}) [val_x,sum_sub h,sum_add h,sum_mul h,sum_Xpow,eval_pow h,eval_lit2 h, eval_lit3 h, eval_lit4 h, eval_lit8 h, eval_lit12 h,sum_inv h, vh,slope_unit,div_eq_mul_inv]
  rw [←physical_port _ pos low]
  unfold energy TreeEnergy132.formula
  simp (config := {maxDischargeDepth := 40}) [val_x,sum_sub h,sum_add h,sum_mul h,sum_Xpow,eval_pow h,eval_lit2 h, eval_lit3 h, eval_lit4 h, eval_lit8 h, eval_lit12 h,sum_inv h,vs,sum_one,
    limit_constant,div_eq_mul_inv]

end
end BranchEval132
