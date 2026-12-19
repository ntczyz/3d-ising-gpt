import Flat228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem derCross (L M n:ℕ) [NeZero L] [NeZero M] (h:2*(n+1)<L) (g:2*(n+1)<M) (q:ℝ) :
    ((derivative (torPoly L q))*torPoly M q).coeff n/(Fintype.card (Tor L):ℂ)=
    ((derivative (torPoly M q))*torPoly L q).coeff n/(Fintype.card (Tor M):ℂ) := by
  have l : (Fintype.card (Tor L):ℂ)≠0 := by exact_mod_cast Fintype.card_pos.ne'
  have v : (Fintype.card (Tor M):ℂ)≠0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [←coeff_X_mul,←coeff_X_mul (derivative (torPoly M q)*torPoly L q),
      ←mul_assoc,←mul_assoc,←pinDeriv L q 0,←pinDeriv M q 0,
      mul_assoc,mul_assoc,coeff_C_mul,coeff_C_mul,pinCross L M (n+1) h g q,
      mul_comm (torPoly L q),mul_div_cancel_left₀ _ l,mul_div_cancel_left₀ _ v]

def cutRoot (r:I→ℂ) (Q:Polynomial ℂ) (i:I) := (∏j∈univ.erase i,(X-C (r j)))*Q

theorem withCut (r:I→ℂ) (P Q:Polynomial ℂ) (s:P=∏i,(X-C (r i))) (i:I) :
    P*Q=(X-C (r i))*cutRoot r Q i := by
  rw [s,cutRoot,←mul_assoc,mul_prod_erase _ (fun j=>X-C (r j)) (mem_univ i)]

theorem differentCuts (r:I→ℂ) (P Q:Polynomial ℂ) (s:P=∏i,(X-C (r i))) :
    derivative P*Q=∑i,cutRoot r Q i := by
  have v : derivative (∏i,(X-C (r i)))=∑i,∏j∈univ.erase i,(X-C (r j)) := by
    have w := derivative_prod (s:=(univ:Finset I).val) (f:=fun i=>X-C (r i))
    simp only [derivative_X_sub_C,mul_one] at w
    unfold Finset.prod Finset.sum
    simp only [erase_val]
    exact w
  rw [s,v,sum_mul]
  rfl

def negPower (r:I→ℂ) (m:ℕ) := (∑i,(r i)⁻¹^m)/(Fintype.card I:ℂ)

def weighted (r:I→ℂ) (Q:Polynomial ℂ) (m k:ℕ) :=
  (∑i,(r i)⁻¹^m*(cutRoot r Q i).coeff k)/(Fintype.card I:ℂ)

theorem markBase (r:I→ℂ) (P Q:Polynomial ℂ) (s:P=∏i,(X-C (r i))) (k:ℕ) :
    weighted r Q 0 k=(derivative P*Q).coeff k/(Fintype.card I:ℂ) := by
  simp only [weighted,pow_zero,one_mul,differentCuts r P Q s,finset_sum_coeff]

theorem markThread (r:I→ℂ) (P Q:Polynomial ℂ) (s:P=∏i,(X-C (r i)))
    (v:∀i,r i≠0) (m k:ℕ) :
    weighted r Q (m+1) k=weighted r Q m (k+1)+negPower r (m+1)*(P*Q).coeff (k+1) := by
  rw [weighted,weighted,negPower,div_mul_eq_mul_div,←add_div,sum_mul,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [withCut r P Q s i,sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,pow_succ]
  field_simp [v i]
  ring

theorem markValue (r:I→ℂ) (P Q:Polynomial ℂ) (s:P=∏i,(X-C (r i)))
    (v:∀i,r i≠0) (m:ℕ) (h:(P*Q).coeff 0=1) :
    negPower r (m+1) = -weighted r Q m 0 := by
  rw [negPower,weighted,←neg_div,←sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [withCut r P Q s i,sub_mul,coeff_sub,coeff_X_mul_zero,coeff_C_mul] at h
  have t : (cutRoot r Q i).coeff 0 = -(r i)⁻¹ := by
    apply mul_left_cancel₀ (v i)
    rw [mul_neg,mul_inv_cancel (v i)]
    rw [←h]
    ring
  rw [t,pow_succ,mul_neg,neg_neg]

#print axioms derCross
#print axioms differentCuts
#print axioms markThread
#print axioms markValue

end Audit228
end
