import Evaluate228
import Table228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

theorem centralDouble (n:ℕ) (h:0<n) : (2*n).choose n=2*(2*n-1).choose (n-1) := by
  cases n with
  | zero => omega
  | succ j =>
    have a : 2*(j+1)=2*j+1+1 := by omega
    rw [a,Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.choose_succ_succ]
    rw [Nat.choose_symm_of_eq_add (n:=2*j+1) (a:=j+1) (b:=j) (by omega)]
    omega

def numerator (n:ℕ) : Polynomial ℤ :=
  C ((2*n-1).choose (n-1):ℤ) -
    ∑ j∈range n,C ((2*n).choose (n+j+1):ℤ)*zStep (2*n+3) j 0

theorem numeratorDegree (n:ℕ) : (numerator n).natDegree≤3*n := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · rw [natDegree_C];exact Nat.zero_le _
  · apply natDegree_sum_le_of_forall_le
    intro j h
    apply (natDegree_C_mul_le _ _).trans
    have v := mem_range.mp h
    exact (zStepDegree _ _ _).trans (by omega)

theorem numeratorExact (q:ℝ) (n:ℕ) (h:0<n) : 2*fromZ (q^2) (numerator n)=4^n*table q n := by
  have a (j:ℕ) :
      directPower (2*n+3) q (j+1) = -fromZ (q^2) (zStep (2*n+3) j 0) := by
    simp only [directPower,←zStepExact,Complex.ofReal_re]
  rw [table,foldCoeff,←mul_div_assoc,mul_div_cancel_left₀ _ (show (4:ℝ)^n≠0 by positivity),centralDouble n h,
      numerator,map_sub,map_sum]
  simp only [map_mul,fromZC,a,mul_neg,sum_neg_distrib]
  push_cast
  ring

#print axioms centralDouble
#print axioms numeratorDegree
#print axioms numeratorExact

end Audit228
end
