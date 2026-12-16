import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Local bond insertion and finite-rank reduction. Planarity only enters
through the determinant formula for the original and perturbed vacuum.
The latter is an external theorem; neither it nor diagonalization of the
infinite-plane symbol is an axiom of these Lean results. -/
namespace Defect189
open Finset Matrix
open scoped BigOperators
noncomputable section
variable {R I L : Type*} [CommRing R]

theorem bond (s t u : R) (h : s*s=1) :
    (1+t*s)*(1+u*s)=1+t*u+(t+u)*s := by
  calc
    _ = 1+t*u*(s*s)+(t+u)*s := by ring
    _ = _ := by rw [h,mul_one]

variable [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
theorem rotate (U : Matrix I L R) (V : Matrix L I R) :
    (1+U*V).det=(1+V*U).det := by
  let M := fromBlocks 1 (-U) V 1
  let P := fromBlocks (1 : Matrix I I R) U 0 (1 : Matrix L L R)
  let Q := fromBlocks (1 : Matrix I I R) 0 (-V) (1 : Matrix L L R)
  have p : P.det=1 := by simp [P,det_fromBlocks_zero₂₁]
  have q : Q.det=1 := by simp [Q,det_fromBlocks_zero₁₂]
  calc
    _ = (P*M).det := by
      simp [P,M,fromBlocks_multiply,det_fromBlocks_zero₁₂]
    _ = (Q*M).det := by rw [det_mul,det_mul,p,q]
    _ = _ := by
      simp [Q,M,fromBlocks_multiply,det_fromBlocks_zero₂₁]
      rw [add_comm]

theorem reduce (W T K : Matrix I I R) (U : Matrix I L R) (V : Matrix L I R)
    (res : (1-W*T)*K=T-W) :
    (1+T*(U*V)-W*(T+U*V)).det=(1-W*T).det*(1+V*K*U).det := by
  have eq : 1+T*(U*V)-W*(T+U*V)=(1-W*T)*(1+(K*U)*V) := by
    rw [Matrix.mul_add, Matrix.mul_add,Matrix.mul_one,←Matrix.mul_assoc (1-W*T) (K*U),
        ←Matrix.mul_assoc (1-W*T) K,res,Matrix.sub_mul,Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    abel
  rw [eq,det_mul,rotate (K*U) V,Matrix.mul_assoc V K U]

theorem projected {S : Type*} [CommRing S] [IsDomain S] {D E f g : S}
    (h : D≠0) (basic : E=D*g) (kw : E=D*f^2) : f^2=g :=
  mul_left_cancel₀ h (kw.symm.trans basic)

open PowerSeries
theorem read (f : PowerSeries R) (base : coeff R 0 f=1) (m : ℕ) :
    coeff R (m+1) (f^2) =
        2*coeff R (m+1) f +
        ∑ i ∈ range m, coeff R (i+1) f * coeff R (m-i) f := by
  rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ, sum_range_succ']
  simp only [Nat.sub_zero,Nat.add_sub_cancel,Nat.sub_self,base,
             Nat.add_sub_add_right,mul_one,one_mul]
  ring

#print axioms bond
#print axioms rotate
#print axioms reduce
#print axioms projected
#print axioms read
end
end Defect189
