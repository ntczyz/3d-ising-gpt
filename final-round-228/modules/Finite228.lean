import Induct228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

/-- Each row stores the residual numerator of H/(t P).
    Removing its constant term times P permits a one-place shift. -/
def stepQ (P H:Polynomial ℂ) : ℕ→ℕ→ℂ
  | 0 => fun k=>H.coeff (k+1)
  | m+1 => fun k=>stepQ P H m (k+1)-stepQ P H m 0*P.coeff (k+1)

variable (L:ℕ) [NeZero L] (q:ℝ)

def directPower : ℕ→ℝ
  | 0=>1
  | j+1=> -(stepQ (torPoly L q) (torPin L q 0) j 0).re

theorem stepCorrect (r:Tor L→ℂ) (e:torPoly L q=∏i,(X-C (r i)))
    (u:∀i,Complex.normSq (r i)=1) (m k:ℕ) :
    stepQ (torPoly L q) (torPin L q 0) m k=weighted r 1 m k := by
  have v (i : Tor L) : r i≠0 := Complex.normSq_pos.mp (by rw [u];exact zero_lt_one)
  induction m generalizing k with
  | zero =>
    have l : (Fintype.card (Tor L):ℂ)≠0 := by exact_mod_cast Fintype.card_pos.ne'
    rw [markBase _ _ _ e,mul_one,←coeff_X_mul,←pinDeriv L q 0,
      coeff_C_mul,mul_div_cancel_left₀ _ l,stepQ]
  | succ m ih =>
    simp only [stepQ,ih]
    rw [markThread _ _ _ e v,
      markValue _ _ _ e v m (by rw [mul_one,unitCoeff]),mul_one,neg_mul,sub_eq_add_neg]

theorem directCorrect (r:Tor L→ℂ) (e:torPoly L q=∏i,(X-C (r i)))
    (u:∀i,Complex.normSq (r i)=1) (m:ℕ) : directPower L q m=(negPower r m).re := by
  cases m with
  | zero =>
    have l : (Fintype.card (Tor L):ℂ)≠0 := by exact_mod_cast Fintype.card_pos.ne'
    simp only [directPower,negPower,pow_zero,sum_const,card_univ,nsmul_eq_mul,
      mul_one,div_self l,Complex.one_re]
  | succ j =>
    have v (i : Tor L) : r i≠0 := Complex.normSq_pos.mp (by rw [u];exact zero_lt_one)
    rw [markValue _ _ 1 e v j (by rw [mul_one,unitCoeff]),Complex.neg_re]
    simp only [directPower,stepCorrect L q r e u]

#print axioms stepCorrect
#print axioms directCorrect

end Audit228
end
