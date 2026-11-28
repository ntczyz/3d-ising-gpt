import CycleLogCluster132
import RodValue131
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace CycleDerivative132
open Sparse57 (Point)
open CyclePolynomial132 CycleLattice132 CycleTrace132 CubicSupport131
open scoped BigOperators
noncomputable section

abbrev rodP (n : Nat) := ensemble (RodTransfer131.rod n)
def logSlope (p : Poly) (w : ℝ) := p.derivative.eval w / p.eval w
def observable (w : ℝ) (N : Nat) := 2*w*(logSlope (P N) w-(N:ℝ)*
  (logSlope (rodP (N-1)) w-logSlope (rodP (N-2)) w))

theorem ensemble_value (w : ℝ) (s : Finset Point) : (ensemble s).eval w=CycleLogCluster132.physical w s := by
  simp [ensemble,CycleLogCluster132.physical,Polynomial.eval_finset_sum]
theorem rod_value (w : ℝ) (n : Nat) : (rodP n).eval w=WalkConvergence131.q w n := ensemble_value w _

theorem log_poly (p : Poly) (w : ℝ) (nz : p.eval w≠0) :
    HasDerivAt (fun x => Real.log (p.eval x)) (logSlope p w) w := (p.hasDerivAt w).log nz

theorem positive (w : ℝ) (hw : 0≤w) (w1 : w≤1) (N : Nat) : 0<(P N).eval w := by
  obtain ⟨one,nn,_,_,_⟩ := CycleLog132.root_bounds w hw w1
  rw [evalP,exact_trace]
  exact add_pos_of_pos_of_nonneg (pow_pos (lt_of_lt_of_le zero_lt_one one) _) (pow_nonneg nn _)

theorem deriv_log (w : ℝ) (hw : 0≤w) (w1 : w≤1) (N : Nat) :
    HasDerivAt (fun x => CycleLog132.logWeight x N)
      (logSlope (P N) w-(N:ℝ)*(logSlope (rodP (N-1)) w-logSlope (rodP (N-2)) w)) w := by
  have rodpos (m : Nat) : (rodP m).eval w≠0 := by
    rw [rod_value]; exact (lt_of_lt_of_le zero_lt_one (WalkConvergence131.q_one_le w m hw)).ne'
  have h := (log_poly (P N) w (positive w hw w1 N).ne').sub
    (((log_poly (rodP (N-1)) w (rodpos _)).sub (log_poly (rodP (N-2)) w (rodpos _))).const_mul (N:ℝ))
  simpa only [CycleLog132.logWeight,evalP,rod_value] using h

theorem physical_slope (w : ℝ) (hw : 0≤w) (w1 : w≤1) (N : Nat) :
    2*w*deriv (fun x => CycleLog132.logWeight x N) w=observable w N := by
  rw [(deriv_log w hw w1 N).deriv]; rfl

def perimeterEnergy (w : ℝ) (s : Finset Point) :=
  (∑ t∈s.powerset,2*(per t:ℝ)*w^per t) / CycleLogCluster132.physical w s

theorem euler_value (w : ℝ) (s : Finset Point) : 2*w*logSlope (ensemble s) w=perimeterEnergy w s := by
  have monomial (n : Nat) : 2*w*((Polynomial.X^n : Poly).derivative.eval w)=2*(n:ℝ)*w^n := by
    rw [Polynomial.derivative_X_pow]; cases n <;> simp [pow_succ]
    ring
  have num : 2*w*((ensemble s).derivative.eval w)=∑ t∈s.powerset,2*(per t:ℝ)*w^per t := by
    simp only [ensemble,map_sum,Polynomial.eval_finset_sum,Finset.mul_sum,monomial]
  unfold logSlope perimeterEnergy
  rw [←mul_div_assoc,num,ensemble_value]

theorem actual (w : ℝ) (hw : 0≤w) (w1 : w≤1) (C : CycleLattice132.Ring (m+2)) :
    2*w*deriv (fun x => CycleLog132.logWeight x (m+3)) w=perimeterEnergy w (carrier C)-
      ((m+3:Nat):ℝ)*(perimeterEnergy w (RodTransfer131.rod (m+2))-perimeterEnergy w (RodTransfer131.rod (m+1))) := by
  rw [physical_slope w hw w1,observable,←physical C,show m+3-1=m+2 by omega,show m+3-2=m+1 by omega]
  simp only [←euler_value,rodP]; ring

def value (w : ℝ) (N : Nat) := 2*w*(P N).derivative.eval w/(P N).eval w-(N:ℝ)*
  (CubeEstimate131.value (N-1,1,1) w-CubeEstimate131.value (N-2,1,1) w)

theorem thermal (w : ℝ) (hw : 0≤w) (w1 : w≤1) (N : Nat) :
    2*w*deriv (fun x => CycleLog132.logWeight x N) w=value w N := by
  have rods (k : Nat) : 2*w*logSlope (rodP k) w=CubeEstimate131.value (k,1,1) w :=
    (euler_value w _).trans (RodValue131.physical_sum w k hw).symm
  rw [physical_slope w hw w1,observable,value,←rods,←rods]
  unfold logSlope; ring

end
end CycleDerivative132
