import BranchBulk132

namespace BranchAlgebra132
open BranchPort132 BranchClosed132 PowerSeries RodBranch131
noncomputable section

def eqn (d : S) := X^4*d^2+(1-X^4)*d-X^2
def slope (d : S) := 1-X^4+2*X^4*d
def speed (d : S) := (4*X^2+8*X^4*d-8*X^4*d^2)*(slope d)⁻¹

theorem port_root : eqn limitPort=0 := by
  have dr : limitPort*root=root-1+X^2 := by
    rw [limitPort,sub_mul,one_mul,mul_assoc,inv_unit value_zero,mul_one]
    ring
  apply cancel (z:=root^2) _ (by simp [value_zero])
  calc
    _ = X^4*(limitPort*root)^2+(1-X^4)*(limitPort*root)*root-X^2*root^2 := by unfold eqn; ring
    _ = (1-X^2)*(root^2-a*root+b) := by rw [dr]; unfold a b; ring
    _ = _ := by rw [quadratic]; ring

theorem unique (d : S) (zero : constantCoeff ℝ d=0) (h : eqn d=0) : d=limitPort := by
  have unit : constantCoeff ℝ (1-X^4+X^4*(d+limitPort))=1 := by simp [zero,limit_constant]
  apply sub_eq_zero.mp
  apply cancel (z:=1-X^4+X^4*(d+limitPort)) _ unit
  have z := port_root
  unfold eqn at h z
  linear_combination h-z

theorem slope_unit (d : S) : constantCoeff ℝ (slope d)=1 := by simp [slope]
theorem sqrt_discriminant : (slope limitPort)^2=(1-X^4)^2+4*X^6 := by
  have h := port_root
  unfold eqn at h
  unfold slope
  linear_combination 4*(X:S)^4*h

theorem speed_eq : 2*Pressure131.E limitPort=speed limitPort := by
  have dz := congrArg Pressure131.E port_root
  rw [eqn,Pressure131.E_sub,additive_E,Pressure131.E_mul,Pressure131.E_mul,
    Pressure131.E_sub,Pressure131.E_one,pow_two limitPort,Pressure131.E_mul,
    Pressure131.E_pow,Pressure131.E_pow] at dz
  have e0 : Pressure131.E (0:S)=0 := by simp [Pressure131.E]
  rw [e0] at dz
  apply cancel (z:=slope limitPort) _ (slope_unit _)
  rw [speed,mul_assoc _ (slope limitPort)⁻¹ (slope limitPort),inv_unit (slope_unit _),mul_one,slope]
  linear_combination 2*dz

/-- The complete resummed energy, expressed only through the quadratic port and X. -/
def energy (d : S) :=
  3*d^2*speed d*(1+d^3)⁻¹
    -3*((2*d*X^2*speed d+4*d^2*X^2)*(1+d^2*X^2)⁻¹)
    +3*((X^4*speed d+8*d*X^4)*(1+d*X^4)⁻¹)
    -12*X^6*(1+X^6)⁻¹

theorem eliminated : gain (correction limitPort)=energy limitPort := by
  rw [correction_gain _ limit_constant,G]
  simp only [gain,additive_E,Pressure131.E_one,zero_add,Pressure131.E_mul,Pressure131.E_pow]
  have d2 : Pressure131.E (limitPort^2)=2*limitPort*Pressure131.E limitPort := by
    rw [pow_two,Pressure131.E_mul]
    ring
  have d3 : Pressure131.E (limitPort^3)=3*limitPort^2*Pressure131.E limitPort := by
    rw [pow_succ limitPort 2,Pressure131.E_mul,d2]
    ring
  rw [d2,d3,energy,←speed_eq]
  ring

theorem all_arms (k : ℕ) : HasSum (contribution k) (coeff ℝ k (energy limitPort)) := by
  rw [←eliminated]
  exact BranchClosed132.all_arms k

theorem true_coefficient (k : ℕ) : 3*(CubicBranch130.coeff k:ℝ)=
    coeff ℝ k (energy limitPort)+BranchBulk132.rest k := by
  rw [←eliminated]
  exact BranchBulk132.thermal k

end
end BranchAlgebra132
