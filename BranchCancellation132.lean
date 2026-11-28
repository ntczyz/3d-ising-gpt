import BranchAlgebra132

namespace BranchCancellation132
open PowerSeries BranchSum132 BranchPort132 BranchClosed132 BranchAlgebra132 RodBranch131
open scoped BigOperators
noncomputable section

def T {R : Type*} [CommRing R] (x y z : R) := 1+x*y*z
def numerator {R : Type*} [CommRing R] (x X y Y z Z : R) :=
  T X Y Z*T x y Z*T x Y z*T X y z
def denominator {R : Type*} [CommRing R] (x X y Y z Z : R) :=
  T x Y Z*T X y Z*T X Y z*T x y z

/-- Every term missing one of the three end changes cancels identically. -/
theorem exchange {R : Type*} [CommRing R] (x X y Y z Z : R) :
    numerator x X y Y z Z-denominator x X y Y z Z=
      (X-x)*(Y-y)*(Z-z)*(1-x*X*y*Y*z*Z) := by
  unfold numerator denominator T
  ring

def kernel (i j k : ℕ) := vertex (port i) (port j) (port k)
theorem kernel_unit (i j k : ℕ) : constantCoeff ℝ (kernel i j k)=1 := by
  simp [kernel,vertex,port_constant]
theorem local_gain (a b c k : ℕ) :
    coeff ℝ k (gain (cross kernel a (a+1) b (b+1) c (c+1)))=
      Orbit131.weight k (TripodFamily131.arms (a+1) (b+1) (c+1)) := by
  apply Eq.trans _ (BranchSum132.single a b c k)
  apply congrArg (coeff ℝ k)
  rw [cross_gain _ kernel_unit,cross_gain _ BranchSum132.Qunit]
  simp only [corners,gain_star,kernel]
  abel

def den (d : S) := (1+d^2*PowerSeries.X^2)^3*(1+PowerSeries.X^6)
theorem den_unit (d : S) : constantCoeff ℝ (den d)=1 := by simp [den]
theorem exact_correction (d : S) :
    correction d-1=(d-PowerSeries.X^2)^3*(1-(d*PowerSeries.X^2)^3)*(den d)⁻¹ := by
  apply cancel (z:=den d) _ (den_unit _)
  have clear : correction d*den d=(1+d^3)*(1+d*PowerSeries.X^4)^3 := by
    change _*(den d)⁻¹*(den d)=_
    rw [mul_assoc,inv_unit (den_unit _),mul_one]
  rw [sub_mul,clear,one_mul,mul_assoc _ (den d)⁻¹ (den d),inv_unit (den_unit _),mul_one]
  unfold den
  ring

def firstUnit : S :=
  let d := limitPort
  ((1+PowerSeries.X^2*d*(1-d))*(1-d))^3*(1-(d*PowerSeries.X^2)^3)*(den d)⁻¹

theorem correction_order : correction limitPort=1+PowerSeries.X^18*firstUnit := by
  let d := limitPort
  have poly := port_root
  change PowerSeries.X^4*d^2+(1-PowerSeries.X^4)*d-PowerSeries.X^2=0 at poly
  have first : d-PowerSeries.X^2=PowerSeries.X^4*d*(1-d) := by linear_combination poly
  have div : d=PowerSeries.X^2*(1+PowerSeries.X^2*d*(1-d)) := by linear_combination poly
  have step : d-PowerSeries.X^2=PowerSeries.X^6*((1+PowerSeries.X^2*d*(1-d))*(1-d)) := by
    rw [first]
    linear_combination (PowerSeries.X:S)^4*(1-d)*div
  have eqn := exact_correction d
  rw [step] at eqn
  change correction d=1+PowerSeries.X^18*(((1+PowerSeries.X^2*d*(1-d))*(1-d))^3*
    (1-(d*PowerSeries.X^2)^3)*(den d)⁻¹)
  linear_combination eqn

theorem first_unit : constantCoeff ℝ firstUnit=1 := by
  simp [firstUnit,limit_constant,constantCoeff_inv,den_unit]

def firstEnergy : S :=
  2*(18*firstUnit+Pressure131.E firstUnit)*(correction limitPort)⁻¹

theorem energy_order : gain (correction limitPort)=PowerSeries.X^18*firstEnergy := by
  have d : Pressure131.E (correction limitPort)=
      PowerSeries.X^18*(18*firstUnit+Pressure131.E firstUnit) := by
    rw [correction_order,additive_E,Pressure131.E_one,zero_add,Pressure131.E_mul,Pressure131.E_pow]
    ring
  rw [gain,d,firstEnergy]
  ring

theorem first_energy : constantCoeff ℝ firstEnergy=36 := by
  have unit : constantCoeff ℝ (correction limitPort)=1 := by simp [correction_order]
  norm_num [firstEnergy,Pressure131.E,first_unit,constantCoeff_inv,unit]

theorem leading : coeff ℝ 18 (energy limitPort)=36 := by
  rw [←eliminated,energy_order,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff_apply,
    first_energy]

theorem lower (k : ℕ) (small : k<18) : coeff ℝ k (energy limitPort)=0 := by
  rw [←eliminated,energy_order,coeff_X_pow_mul',if_neg (by omega)]

end
end BranchCancellation132
