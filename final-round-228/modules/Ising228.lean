import Projection228
import Yang192
import Mathlib.Algebra.Polynomial.Roots
set_option autoImplicit false
noncomputable section
namespace Audit228
open Real Finset Filter
open scoped Topology
variable {I S : Type} [Fintype I] [Fintype S]

open Circle192 Polynomial
variable {E : Type} [DecidableEq I] [DecidableEq E]
variable (a b : E→I) (F : Finset E)

def cutSize (S : Finset I) := (F.filter fun j=>¬(a j∈S ↔ b j∈S)).card

theorem wtPower (q : ℝ) (S : Finset I) :
    wt a b (fun _=>q) F S=(q:ℂ)^cutSize a b F S := by
  unfold wt cutSize
  rw [←prod_const,prod_filter]
  apply prod_congr rfl
  intro i _
  simp only [wire,ite_not]

theorem partitionEval (q t : ℝ) :
    (gas Finset.card (cutSize a b F) q t:ℂ)=Yang192.poly a b (fun _=>q) F t := by
  unfold gas Yang192.poly Z
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro S _
  rw [wtPower,site,prod_const,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow,mul_comm]

theorem spinEmpty : ∃S:Finset I,S.card=0 ∧ cutSize a b F S=0 := by
  exact ⟨∅,by simp [cutSize]⟩

def isingPoly (q:ℝ) : Polynomial ℂ :=
  ∑ S:Finset I, C ((q:ℂ)^cutSize a b F S)*X^S.card

theorem polyEval (q:ℝ) (t:ℂ) :
    (isingPoly a b F q).eval t=Yang192.poly a b (fun _=>q) F t := by
  unfold isingPoly Yang192.poly Z
  rw [eval_finset_sum]
  apply sum_congr rfl
  intro S _
  rw [eval_mul,eval_C,eval_pow,eval_X,wtPower,site,prod_const]

theorem polyTop (q:ℝ) :
    (isingPoly a b F q).Monic ∧ (isingPoly a b F q).natDegree=Fintype.card I := by
  have l : (isingPoly a b F q).natDegree≤Fintype.card I := by
    apply natDegree_sum_le_of_forall_le
    intro S _
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_X_pow]
    exact card_le_univ _
  have h : (isingPoly a b F q).coeff (Fintype.card I)=1 := by
    rw [isingPoly,finset_sum_coeff,sum_eq_single (univ:Finset I)]
    · simp [coeff_C_mul_X_pow,cutSize]
    · intro S _ ne
      rw [coeff_C_mul_X_pow,if_neg]
      exact fun h=>ne (eq_univ_of_card S h.symm)
    · simp
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ l h,
    natDegree_eq_of_le_of_coeff_ne_zero l (by rw [h]; exact one_ne_zero)⟩

#print axioms Yang192.unit
#print axioms partitionEval
#print axioms polyEval
#print axioms polyTop

end Audit228
end
