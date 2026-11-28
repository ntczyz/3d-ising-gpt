import BranchEval132
import CycleSector132
import SizeEstimate131

namespace RingBudget132
open PowerSeries RodBranch131 BranchPort132 BranchWiener132 BranchEval132
open JetDisk130 (c radius)
open CyclePolynomial132 (P promote localEnergy interaction)
noncomputable section

def weak : S := a-root
def ratio : S := weak*root⁻¹
theorem root_form : root=1+X^4*limitPort := by
  apply cancel (z:=root) _ value_zero
  have h : limitPort*root=root-1+X^2 := by
    rw [limitPort,sub_mul,one_mul,mul_assoc,inv_unit value_zero,mul_one]; ring
  rw [add_mul,one_mul,mul_assoc,h]
  have f := quadratic
  unfold a b at f
  linear_combination f
theorem weak_form : weak=X^4*(1-limitPort) := by rw [weak,a,root_form]; ring
theorem ratio_mul : ratio*root=weak := by rw [ratio,mul_assoc,inv_unit value_zero,mul_one]
theorem small_zero : constantCoeff ℝ ratio=0 := by simp [ratio,weak_form]
theorem inv_root : Bound root⁻¹ 2 := by
  apply invBound value_zero
  rw [root_form,show (1:S)-(1+X^4*limitPort)= -(X^4*limitPort) by ring]
  exact weaken (bneg (bmul (bx 4) port_bound)) (by norm_num [radius])
theorem small : Bound ratio (1/2) := by
  rw [ratio,weak_form]
  exact weaken (bmul (bmul (bx 4) (bsub bone port_bound)) inv_root) (by norm_num [radius])
theorem p_formula (n : ℕ) : promote (P n)=root^n+weak^n := by
  have rsum : root+weak=a := by rw [weak]; ring
  have rprod : root*weak=b := by unfold weak; linear_combination -quadratic
  refine Nat.twoStepInduction (P:=fun n => promote (P n)=root^n+weak^n) ?_ ?_ (fun i h j => ?_) n
  · simp [P,CyclePolynomial132.promote]; ring
  · simp [P,CyclePolynomial132.promote,rsum,a]
  · change promote (P (i+2))=_
    have step : promote (P (i+2))=a*promote (P (i+1))-b*promote (P i) := by
      simp [P,CyclePolynomial132.promote,a,b]
    rw [step,h,j,←rsum,←rprod]
    simp only [pow_succ]; ring
theorem p_factor (n : ℕ) : promote (P n)=root^n*(1+ratio^n) := by
  rw [p_formula,mul_add,mul_one,←mul_pow,mul_comm root ratio,ratio_mul]
theorem formal_gain (n : ℕ) : localEnergy n=gain (promote (P n)) := by
  unfold localEnergy CyclePolynomial132.energy gain
  congr 1
  ext k
  rw [coeff_mk]
  have h := Pressure131.coeff_E (promote (P n)) k
  change _=coeff ℝ k (2*Pressure131.E (promote (P n)))
  rw [two_mul (Pressure131.E _),map_add]
  change _=c (Pressure131.E _) k+c (Pressure131.E _) k
  rw [h]; unfold c; ring

theorem root_speed : 2*Pressure131.E root=8*X^4*limitPort+X^4*BranchAlgebra132.speed limitPort := by
  rw [root_form,additive_E,Pressure131.E_one,zero_add,Pressure131.E_mul,Pressure131.E_pow,
    ←BranchAlgebra132.speed_eq]
  norm_num; ring
theorem scale {f : S} {b : ℝ} (h : Bound f b) (n : ℕ) : Bound ((n:S)*f) (n*b) := by
  induction n with
  | zero => simpa using bzero
  | succ n ih => simpa only [Nat.cast_succ,add_mul,one_mul] using badd ih h
theorem slope_bound : Bound (BranchAlgebra132.slope limitPort)⁻¹ 2 := by
  apply invBound (BranchAlgebra132.slope_unit _)
  have idn : 1-BranchAlgebra132.slope limitPort=X^4-(X^4*limitPort+X^4*limitPort) := by
    unfold BranchAlgebra132.slope; ring
  rw [idn]
  exact weaken (bsub (bx 4) (badd (bmul (bx 4) port_bound) (bmul (bx 4) port_bound))) (by norm_num [radius])
theorem port_speed_bound : Bound (BranchAlgebra132.speed limitPort) 1 := by
  unfold BranchAlgebra132.speed
  exact weaken (bmul (bsub (badd (scale (bx 2) 4) (bmul (scale (bx 4) 8) port_bound))
    (bmul (scale (bx 4) 8) (bpow port_bound 2))) slope_bound) (by norm_num [radius])
theorem root_speed_bound : Bound (2*Pressure131.E root) 1 := by
  rw [root_speed]
  exact weaken (badd (bmul (scale (bx 4) 8) port_bound) (bmul (bx 4) port_speed_bound)) (by norm_num [radius])
theorem gain_bound : Bound (gain root) 2 := by simpa only [one_mul] using bmul root_speed_bound inv_root
theorem ratio_speed_bound : Bound (2*Pressure131.E ratio) 4 := by
  have h := congrArg Pressure131.E ratio_mul
  rw [Pressure131.E_mul,weak,Pressure131.E_sub,a,additive_E,Pressure131.E_one,
    zero_add,Pressure131.E_pow] at h
  have idn : 2*Pressure131.E ratio=(8*X^4-(1+ratio)*(2*Pressure131.E root))*root⁻¹ := by
    apply cancel (z:=root) _ value_zero
    rw [mul_assoc _ root⁻¹ root,inv_unit value_zero,mul_one]
    norm_num at h
    linear_combination 2*h
  rw [idn]
  exact weaken (bmul (bsub (scale (bx 4) 8) (bmul (badd bone small) root_speed_bound)) inv_root)
    (by norm_num [radius])
theorem shifted (n : ℕ) : Bound (1+ratio^(n+1))⁻¹ 2 := by
  apply invBound (by simp [small_zero])
  rw [show (1:S)-(1+ratio^(n+1))= -(ratio^(n+1)) by ring]
  exact weaken (bneg (bpow small (n+1)))
    (by
      simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1)
        (by omega : 1≤n+1))
theorem e_power (n : ℕ) : Pressure131.E (ratio^(n+1))=(n+1:S)*ratio^n*Pressure131.E ratio := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ ratio (n+1),Pressure131.E_mul,ih,pow_succ ratio n,Nat.cast_succ]
    ring
theorem local_factor (n : ℕ) :
    localEnergy (n+1) = ((n+1:ℕ):S)*gain root+
      ((n+1:ℕ):S)*(ratio^n*(2*Pressure131.E ratio)*(1+ratio^(n+1))⁻¹) := by
  rw [formal_gain,p_factor,gain_mul (by simp [value_zero]) (by simp [small_zero]),
    WalkProduct131.gain_pow value_zero]
  congr 1
  rw [gain,additive_E,Pressure131.E_one,zero_add,e_power,Nat.cast_succ]
  ring
def constant : ℝ := 10
theorem const_pos : 0<constant := by unfold constant; positivity
theorem local_bound (n : ℕ) : Bound (localEnergy (n+1)) ((n+1)*constant) := by
  rw [local_factor]
  have h : Bound (ratio^n) 1 := weaken (bpow small n) (pow_le_one _ (by norm_num) (by norm_num))
  apply weaken (badd (scale gain_bound (n+1)) (scale (bmul (bmul h ratio_speed_bound) (shifted n)) (n+1)))
  simp only [Nat.cast_succ,Nat.cast_one,one_mul]
  unfold constant
  nlinarith only [show (0:ℝ)≤n by positivity]

def rodE (n : ℕ) := Linked131.F CubicSupport131.per (RodTransfer131.rod n)
theorem rod_bound (n : ℕ) : Bound (rodE n) (3*((n:ℝ)+2)) := by
  intro k
  have h := CubeEstimate131.layer_budget (n,1,1) (k+1)
  have major := SizeEstimate131.majorizes (n,1,1)
  have cap : SizeEstimate131.major (n,1,1)≤3*((n:ℝ)+2) := by
    simp [SizeEstimate131.major]; linarith
  exact (h.trans major).trans cap
def allowance (n : ℕ) : ℝ := (constant+6)*((n:ℝ)+2)^2
theorem allowance_nonneg (n : ℕ) : 0≤allowance n := by
  have h := const_pos
  unfold allowance
  positivity
theorem interaction_bound (n : ℕ) (pos : 0<n) : Bound (interaction n) (allowance n) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  have eqn : interaction (j+1)=localEnergy (j+1)-((j+1:ℕ):S)*(rodE ((j+1)-1)-rodE ((j+1)-2)) := by
    unfold interaction rodE
    simp
  rw [eqn]
  apply weaken (bsub (local_bound j) (scale (bsub (rod_bound _) (rod_bound _)) (j+1)))
  have ha : (((j+1)-1:ℕ):ℝ)≤(j:ℝ)+1 := by exact_mod_cast (by omega : j+1-1≤j+1)
  have hb : (((j+1)-2:ℕ):ℝ)≤(j:ℝ)+1 := by exact_mod_cast (by omega : j+1-2≤j+1)
  unfold allowance
  simp only [Nat.cast_succ]
  have jpos : 0≤(j:ℝ)+1 := by positivity
  nlinarith only [mul_nonneg jpos (sub_nonneg.mpr ha),mul_nonneg jpos (sub_nonneg.mpr hb),
    sq_nonneg (j:ℝ),mul_nonneg (sq_nonneg ((j:ℝ)+2)) const_pos.le,
    mul_nonneg jpos const_pos.le,show 0≤(j:ℝ) by positivity,const_pos.le]

end
end RingBudget132
