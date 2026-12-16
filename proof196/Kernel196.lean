import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
/-! On y=s/4, z=y(1+z)^2 has a triangular kernel for every observable. -/
namespace Kernel196
open PowerSeries Finset
open scoped BigOperators
noncomputable section

def ballot : ℕ → ℕ → ℕ
  | 0,k => if k=0 then 1 else 0
  | _+1,0 => 0
  | n+1,k+1 => ballot n k+2*ballot n (k+1)+ballot n (k+2)

theorem triangle (n k : ℕ) (h : n<k) : ballot n k=0 := by
  induction n generalizing k with
  | zero => simp [ballot,Nat.ne_of_gt h]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [ballot,ih _ (by omega),ih (k+1) (by omega),ih (k+2) (by omega)]

theorem diag (n : ℕ) : ballot n n=1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ballot,ih,triangle n (n+1) (by omega),triangle n (n+2) (by omega)]

variable {R : Type*} [CommRing R]
theorem power (z : PowerSeries R) (h : z=X*(1+z)^2) (n k : ℕ) :
    coeff R n (z^k)=(ballot n k:R) := by
  have eq (j : ℕ) : z^(j+1)=X*(z^j+(z^(j+1)+z^(j+1))+z^(j+2)) := by
    calc
      _ = z^j*(X*(1+z)^2) := by rw [←h,pow_succ]
      _ = _ := by ring
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [ballot]
    | succ k => rw [eq]; simp [ballot]
  | succ n ih =>
    cases k with
    | zero => simp [ballot]
    | succ k =>
      rw [eq,coeff_succ_X_mul,map_add,map_add,map_add,ih,ih,ih,ballot]
      push_cast
      ring

theorem integrate (z : PowerSeries R) (h : z=X*(1+z)^2) (a : ℕ → R) (n : ℕ) :
    coeff R n (∑ k ∈ range (n+1), C R (a k)*z^k) =
      ∑ k ∈ range (n+1), a k*(ballot n k:R) := by
  simp only [map_sum,coeff_C_mul,power z h]

#print axioms triangle
#print axioms diag
#print axioms power
#print axioms integrate
end
end Kernel196
