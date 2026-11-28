import RingGerm132
import CycleDerivative132

namespace RingValue132
open CyclePolynomial132 BranchWiener132 BranchEval132 RingBudget132
open PowerSeries RodBranch131
open JetDisk130 (radius c)
open scoped BigOperators
noncomputable section

theorem poly_coeff (p : Poly) (k : ℕ) : c (promote p) k=p.coeff k := Polynomial.coeff_coe p k
theorem poly_good (p : Poly) : Good (promote p) := by
  let f := fun k : ℕ => |p.coeff k| *radius^k
  refine ⟨∑ k∈p.support,f k,fun n => ?_⟩
  change (∑ k∈Finset.range (n+1),|c (promote p) k| *radius^k)≤_
  simp_rw [poly_coeff]
  let r := Finset.range (n+1)
  have eqn : (∑ k∈r∩p.support,f k)=∑ k∈r,f k := by
    apply Finset.sum_subset (Finset.inter_subset_left _ _)
    intro k hk out
    have zero := Polynomial.not_mem_support_iff.mp (fun hp => out (Finset.mem_inter.mpr ⟨hk,hp⟩))
    simp [f,zero]
  change (∑ k∈r,f k)≤_
  rw [←eqn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right _ _) (fun _ _ _ => by dsimp [f]; positivity)
theorem poly_value (p : Poly) (w : ℝ) : val w (promote p)=p.eval w := by
  unfold val
  simp_rw [poly_coeff]
  rw [tsum_eq_sum (s:=p.support) (fun k out => by rw [Polynomial.not_mem_support_iff.mp out,zero_mul])]
  rw [Polynomial.eval_eq_sum,Polynomial.sum_def]
theorem euler (p : Poly) : 2*Pressure131.E (promote p)=promote (2*Polynomial.X*(Polynomial.derivative p)) := by
  simp only [Pressure131.E,promote,map_mul,map_ofNat,Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_X,PowerSeries.derivative_coe]
  ring
theorem local_value (w : ℝ) (hw : 0≤w) (cold : w≤radius) (n : ℕ) (pos : 0<n) :
    val w (localEnergy n)=2*w*(P n).derivative.eval w/(P n).eval w := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  have norm := (abs_of_nonneg hw).trans_le cold
  have unit : constantCoeff ℝ (promote (P (j+1)))=1 := by rw [p_factor]; simp [value_zero,RingBudget132.small_zero]
  have idn := gain_times unit
  rw [←formal_gain,euler] at idn
  have eqn := congrArg (val w) idn
  rw [sum_mul norm ⟨_,local_bound j⟩ (poly_good _),poly_value,poly_value] at eqn
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X] at eqn
  exact (eq_div_iff (CycleDerivative132.positive w hw (cold.trans (by norm_num [radius])) _).ne').mpr eqn
theorem rod_value (w : ℝ) (hw : |w|≤radius) (n : ℕ) :
    val w (rodE n)=CubeEstimate131.value (n,1,1) w := CubeEstimate131.physical_value (n,1,1) w hw
theorem evaluated (w : ℝ) (hw : 0≤w) (cold : w≤radius) (n : ℕ) (pos : 0<n) :
    val w (interaction n)=CycleDerivative132.value w n := by
  have norm := (abs_of_nonneg hw).trans_le cold
  have lg : Good (localEnergy n) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    exact ⟨_,local_bound j⟩
  have rg (m : ℕ) : Good (rodE m) := ⟨_,rod_bound m⟩
  have idn : interaction n=localEnergy n-(n:S)*(rodE (n-1)-rodE (n-2)) := by simp [interaction,rodE]
  rw [idn,sum_sub norm lg (good_mul (good_nat n) (good_sub (rg _) (rg _))),
    sum_mul norm (good_nat n) (good_sub (rg _) (rg _)),sum_sub norm (rg _) (rg _),eval_nat norm,
    rod_value _ norm,rod_value _ norm,local_value w hw cold n pos]
  rfl
def thermal (w : ℝ) (n : ℕ) := ((RingCount132.rings n).card:ℝ)*(2*w*deriv (fun z => CycleLog132.logWeight z n) w)
theorem row (w : ℝ) (hw : 0≤w) (cold : w≤radius) (n : ℕ) : RingGerm132.evaluated w n=thermal w n := by
  by_cases live : (RingCount132.rings n).Nonempty
  · rw [RingGerm132.evaluated,thermal,evaluated w hw cold n (RingGerm132.positive_len live),
      CycleDerivative132.thermal w hw (cold.trans (by norm_num [radius]))]
  · simp [RingGerm132.evaluated,thermal,Finset.not_nonempty_iff_eq_empty.mp live]

theorem physical (K : ℝ) (cold : Real.exp (-2*K)≤radius/2) :
    let w:=Real.exp (-2*K)
    3*(1-FreeState105.correlation K 1)=
      2*w*deriv (fun z => Real.log (WalkProductDerivative131.product z)) w+
      8*TreeEnergy132.formula w (TreeRealRatio132.portLimit w)+
      (∑' n : ℕ,thermal w n)+∑' k : ℕ,CycleSector132.rest k*w^k := by
  have small := cold.trans (by norm_num [radius] : radius/2≤radius)
  simpa only [row _ (Real.exp_pos _).le small] using RingGerm132.physical K cold
theorem tail (w : ℝ) (hw : 0≤w) (cold : w≤radius/2) (N : ℕ) (lo : 2≤N) :
    ∑' j : ℕ,‖thermal w (N+j)‖≤40*((N:ℝ)+2)^2*(3/8:ℝ)^N := by
  have small := cold.trans (by norm_num [radius] : radius/2≤radius)
  simpa only [row _ hw small] using RingGerm132.length_tail w hw cold N lo

#print axioms physical
#print axioms tail
end
end RingValue132
