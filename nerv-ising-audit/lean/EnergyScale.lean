import EnergyForce

open Cubic Filter Topology Set
noncomputable section
namespace ColumnEnergy
variable {N : ℕ} [NeZero N] {K L u h : ℝ}

theorem loss_anti (hK : K ≤ L) (hu : u ≤ h) : loss L h ≤ loss K u :=
  Real.exp_le_exp.mpr (by linarith)

theorem mag_mono (hN : 3 ≤ N) (hu : 0 < u) :
    MonotoneOn (fun J => torusMag N J u) (Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi _)
    (mag_diff N u).continuous.continuousOn (mag_diff N u).differentiableOn ?_
  intro J hJ
  have hp : 0 < J := interior_subset hJ
  exact le_trans
    (mul_nonneg (mul_nonneg (by norm_num) (loss_pos J u).le) (mag_nn N J hu))
    (mag_force hN hp hu)

theorem mag_jump (hN : 3 ≤ N) (hK : 0 < K) (hKL : K ≤ L) (hu : 0 < u) (huh : u ≤ h) :
    (3 * loss L h * (L-K)) * torusMag N K u ≤ torusMag N L u - torusMag N K u := by
  let c := 3 * loss L h * torusMag N K u
  let g (J : ℝ) := torusMag N J u - J*c
  have dg : Differentiable ℝ g := (mag_diff N u).sub (differentiable_id.mul_const c)
  have hi : MonotoneOn g (Icc K L) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) dg.continuous.continuousOn
      dg.differentiableOn ?_
    intro J hJ
    have hj : J ∈ Icc K L := interior_subset hJ
    have jp : 0 < J := hK.trans_le hj.1
    have hl : c ≤ 3 * loss J u * torusMag N J u :=
      mul_le_mul (mul_le_mul_of_nonneg_left (loss_anti hj.2 huh) (by norm_num))
        (mag_mono hN hu hK jp hj.1) (mag_nn N K hu)
        (mul_nonneg (by norm_num) (loss_pos J u).le)
    have hd : deriv g J = deriv (fun t => torusMag N t u) J - c := by
      simpa only [one_mul] using!
        (((mag_diff N u J).hasDerivAt).fun_sub ((hasDerivAt_id' J).mul_const c)).deriv
    rw [hd]
    exact sub_nonneg.mpr (hl.trans (mag_force hN jp hu))
  have stepK := hi (left_mem_Icc.mpr hKL) (right_mem_Icc.mpr hKL) hKL
  unfold g c at stepK
  linarith only [stepK]

theorem p_field (N : ℕ) [NeZero N] (K : ℝ) :
    Differentiable ℝ (fun v => fieldPeriodicPressure K v N) := by
  have hz : Differentiable ℝ (fieldSpinSum N K) := by unfold fieldSpinSum; fun_prop
  simp only [fieldPeriodicPressure, dif_neg (NeZero.ne N)]
  exact (hz.log (fun x => (fieldSpinSum_pos N K x).ne')).div_const _

theorem pressure_jump (hN : 3 ≤ N) (hK : 0 < K) (hKL : K ≤ L) (hu : 0 ≤ u) (huh : u ≤ h) :
    3 * loss L h * (L-K) * (fieldPeriodicPressure K h N - fieldPeriodicPressure K u N) ≤
      (fieldPeriodicPressure L h N - fieldPeriodicPressure K h N) -
      (fieldPeriodicPressure L u N - fieldPeriodicPressure K u N) := by
  let c := 3 * loss L h * (L-K)
  let g (v : ℝ) := (fieldPeriodicPressure L v N - fieldPeriodicPressure K v N) -
      c * fieldPeriodicPressure K v N
  have dg : Differentiable ℝ g :=
    ((p_field N L).sub (p_field N K)).sub ((p_field N K).const_mul c)
  have hg : MonotoneOn g (Icc u h) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) dg.continuous.continuousOn
      dg.differentiableOn ?_
    intro v hv
    rw [interior_Icc] at hv
    have hd : deriv g v = torusMag N L v - torusMag N K v - c * torusMag N K v :=
      (((p_field N L v).hasDerivAt.sub (p_field N K v).hasDerivAt).sub
        ((p_field N K v).hasDerivAt.const_mul c)).deriv
    rw [hd]
    exact sub_nonneg.mpr (mag_jump hN hK hKL (hu.trans_lt hv.1) hv.2.le)
  have hs := hg (left_mem_Icc.mpr huh) (right_mem_Icc.mpr huh) huh
  unfold g c at hs
  linarith only [hs]

#print axioms mag_mono
#print axioms mag_jump
#print axioms pressure_jump
end ColumnEnergy
