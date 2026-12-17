import Fields223
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
set_option autoImplicit false
namespace Infra226
open Field223 Real Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
def ray (t : ℝ) (c : V→ℝ) := fun i=>t*c i
theorem rayEnergy (S : Finset V) (J : V→V→ℝ) (c : V→ℝ) (s : V→Bool) (x : ℝ) :
    energy S J (ray x c) s=energy S J 0 s+x*linear S c s := by
  unfold energy ray linear
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.zero_apply]
  ring

theorem rayWeight (S : Finset V) (J : V→V→ℝ) (c : V→ℝ) (s : V→Bool) (x : ℝ) :
    HasDerivAt (fun t=>weight S J (ray t c) s)
      (weight S J (ray x c) s * linear S c s) x := by
  simp only [weight,rayEnergy]
  have y := ((hasDerivAt_id' x).mul_const (linear S c s)).const_add (energy S J 0 s)
  simpa only [one_mul] using y.exp

theorem rayPartition (S : Finset V) (J : V→V→ℝ) (c : V→ℝ) (x : ℝ) :
    HasDerivAt (fun t=>partition S J (ray t c)) (raw S J (ray x c) c id) x := by
  exact HasDerivAt.sum (u:=univ) (A:=fun s t=>weight S J (ray t c) s)
    (fun s _=>rayWeight S J c s x)

theorem rayRaw (S : Finset V) (J : V→V→ℝ) (c : V→ℝ) (x : ℝ) :
    HasDerivAt (fun t=>raw S J (ray t c) c id)
      (raw S J (ray x c) c (fun a=>a^2)) x := by
  apply HasDerivAt.sum (A:=fun s t=>weight S J (ray t c) s * linear S c s)
  intro s _
  simpa only [mul_assoc,pow_two] using (rayWeight S J c s x).mul_const (linear S c s)

theorem rayPressure (S : Finset V) (J : V→V→ℝ) (c : V→ℝ) (x : ℝ) :
    HasDerivAt (fun t=>log (partition S J (ray t c))) (mean S J (ray x c) c) x :=
  (rayPartition S J c x).log (partitionPos S J _).ne'

theorem meanDerivative (S : Finset V) (J : V→V→ℝ) (c : V→ℝ) (x : ℝ) :
    HasDerivAt (fun t=>mean S J (ray t c) c) (variance S J (ray x c) c) x := by
  have g := (partitionPos S J (ray x c)).ne'
  have t := (rayRaw S J c x).div (rayPartition S J c x) g
  unfold variance mean
  convert t using 1
  field_simp [g]
  ring

#print axioms rayWeight
#print axioms rayPartition
#print axioms rayRaw
#print axioms rayPressure
#print axioms meanDerivative
end
end Infra226
