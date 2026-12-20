import EnergyFull

open Cubic ColumnEnergy
open private spinMean spinCov spinMean_deriv from Switch.Torus
open private torusMag_diff from Switch.StrongBarrier
noncomputable section
namespace ABF

variable {N : ℕ} [NeZero N]

def dens (N : ℕ) [NeZero N] (J v : ℝ) : ℝ :=
  spinMean J v (area (N := N)) / (N:ℝ)^3

theorem dweight_T (J v : ℝ) (σ : Config N) :
    HasDerivAt (fun x => torusWeight x v σ) (torusWeight J v σ * area σ) J := by
  change HasDerivAt (fun x => Real.exp (x * area σ + v * torusSpin σ))
    (Real.exp (J * area σ + v * torusSpin σ) * area σ) J
  simpa only [one_mul] using
    (((hasDerivAt_id' J).mul_const (area σ)).add_const (v * torusSpin σ)).exp

theorem dweight_H (J v : ℝ) (σ : Config N) :
    HasDerivAt (fun x => torusWeight J x σ) (torusWeight J v σ * torusSpin σ) v := by
  change HasDerivAt (fun x => Real.exp (J * area σ + x * torusSpin σ))
    (Real.exp (J * area σ + v * torusSpin σ) * torusSpin σ) v
  simpa only [one_mul] using
    (((hasDerivAt_id' v).mul_const (torusSpin σ)).const_add (J * area σ)).exp

theorem dpressure_T (N : ℕ) [NeZero N] (J v : ℝ) :
    HasDerivAt (fun x => fieldPeriodicPressure x v N) (dens N J v) J := by
  have hd : HasDerivAt (fun x => fieldSpinSum N x v)
      (∑ σ : Config N, torusWeight J v σ * area σ) J := by
    change HasDerivAt (fun x => ∑ σ : Config N, torusWeight x v σ) _ J
    exact HasDerivAt.fun_sum fun σ _ => dweight_T J v σ
  simp only [fieldPeriodicPressure,dif_neg (NeZero.ne N)]
  exact (hd.log (fieldSpinSum_pos N J v).ne').div_const _

theorem dpressure_H (N : ℕ) [NeZero N] (J v : ℝ) :
    HasDerivAt (fun x => fieldPeriodicPressure J x N) (torusMag N J v) v :=
  (p_field N J v).hasDerivAt

private theorem slice (m : ℝ → ℝ → ℝ)
    (d : Differentiable ℝ (fun x : ℝ × ℝ => m x.1 x.2)) (J : ℝ) :
    Differentiable ℝ (m J) := by
  have hp : Differentiable ℝ (fun y : ℝ => (J,y)) := by fun_prop
  exact d.comp hp

theorem mag_field (N : ℕ) [NeZero N] (J : ℝ) : Differentiable ℝ (torusMag N J) :=
  slice (torusMag N) (torusMag_diff N) J

theorem cov_symm (J v : ℝ) (A B : Config N → ℝ) :
    spinCov J v A B = spinCov J v B A := by
  unfold spinCov
  rw [mul_comm (spinMean J v A),show (fun σ => A σ * B σ) = (fun σ => B σ * A σ) by
    funext σ; exact mul_comm _ _]

theorem dens_field (N : ℕ) [NeZero N] (J : ℝ) : Differentiable ℝ (dens N J) := by
  have d : Differentiable ℝ (fieldSpinSum N J) := by unfold fieldSpinSum; fun_prop
  unfold dens spinMean
  refine Differentiable.div_const (Differentiable.div ?_ d (fun h => (fieldSpinSum_pos N J h).ne')) _
  intro v
  have hz : HasDerivAt (fun x => ∑ σ : Config N, torusWeight J x σ * area σ)
      (∑ σ : Config N, (torusWeight J v σ * torusSpin σ) * area σ) v := by
    exact HasDerivAt.fun_sum (fun σ _ => (dweight_H J v σ).mul_const (area σ))
  exact hz.differentiableAt

theorem maxwell (N : ℕ) [NeZero N] (J v : ℝ) :
    HasDerivAt (dens N J) (deriv (fun x => torusMag N x v) J) v := by
  have dE : deriv (dens N J) v =
      spinCov J v (area (N := N)) torusSpin / (N:ℝ)^3 := by
    unfold dens
    rw [deriv_div_const]
    exact congrArg (fun x => x / (N:ℝ)^3)
      (spinMean_deriv (fun _ => J) id v area torusSpin (dweight_H J v))
  have e : (fun x => torusMag N x v) =
      (fun x => spinMean x v (torusSpin (N := N)) / (N:ℝ)^3) :=
    funext fun x => torusMag_eq N x v
  have dM : deriv (fun x => torusMag N x v) J =
      spinCov J v (torusSpin (N := N)) area / (N:ℝ)^3 := by
    rw [e,deriv_div_const]
    exact congrArg (fun x => x / (N:ℝ)^3)
      (spinMean_deriv id (fun _ => v) J torusSpin area (dweight_T J v))
  rw [dM,cov_symm,← dE]
  exact (dens_field N J v).hasDerivAt

#print axioms dpressure_T
#print axioms dpressure_H
#print axioms maxwell
end ABF
