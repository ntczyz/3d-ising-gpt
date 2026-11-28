import CycleWeight132
import Mathlib.Algebra.Polynomial.Roots

namespace CyclePolynomial132
open Sparse57 (Point)
open CycleTrace132 CycleLattice132 CubicSupport131
open scoped BigOperators
noncomputable section

abbrev Poly := Polynomial ℝ
def P : ℕ → Poly
  | 0 => 2
  | 1 => 1+Polynomial.X^4
  | n+2 => (1+Polynomial.X^4)*P (n+1)-(Polynomial.X^4-Polynomial.X^6)*P n

theorem evalP (w : ℝ) (n : ℕ) : (P n).eval w=Z w n := by
  refine Nat.twoStepInduction (P:=fun k => (P k).eval w=Z w k) ?_ ?_ (fun j h g => ?_) n
  · simp [P,Z,Matrix.trace,Fin.sum_univ_two]
  · simp [P,Z,trace_T,a]
  · change (P (j+2)).eval w=Z w (j+2)
    rw [P,recurrence]
    simp [a,b,g,h]

def ensemble (s : Finset Point) : Poly := ∑ t∈s.powerset,Polynomial.X^(per t)

theorem physical (C : CycleLattice132.Ring n) : ensemble (carrier C)=P (n+1) := by
  apply Polynomial.funext
  intro w
  rw [evalP,←partition w C]
  simp [ensemble,Polynomial.eval_finset_sum]

def promote (p : Poly) : PowerSeries ℝ := Polynomial.coeToPowerSeries.ringHom p
theorem promote_ensemble (s : Finset Point) : promote (ensemble s)=Linked131.Q per s := by
  simp only [promote,ensemble,map_sum,map_pow,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_X,Linked131.Q]

def energy (z : PowerSeries ℝ) : PowerSeries ℝ :=
  (PowerSeries.mk fun k => 2*(k:ℝ)*PowerSeries.coeff ℝ k z)*z⁻¹

theorem physical_energy (C : CycleLattice132.Ring n) : Linked131.F per (carrier C)=energy (promote (P (n+1))) := by
  rw [←physical C,promote_ensemble]
  unfold Linked131.F energy
  congr 1
  ext k
  rw [PowerSeries.coeff_mk,Linked131.coeff_Q,Linked131.coeff_energy]

def localEnergy (n : Nat) := energy (promote (P n))
def interaction (n : Nat) := localEnergy n-PowerSeries.C ℝ (n:ℝ)*
  (Linked131.F per (RodTransfer131.rod (n-1))-Linked131.F per (RodTransfer131.rod (n-2)))

theorem all_orders (C : CycleLattice132.Ring (m+2)) :
    PowerSeries.mk (fun k => Orbit131.weight k (carrier C))=interaction (m+3) := by
  rw [CycleWeight132.formal,physical_energy]
  unfold interaction localEnergy
  rfl

end
end CyclePolynomial132
