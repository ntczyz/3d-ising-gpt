import GKS198
import Mathlib.Tactic.LinearCombination

namespace Ferro198
open GraphSources105
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {t : ℝ} {w d : Weight V} {b : V → ℕ}

theorem remove (hw : w = bond d t b) (p : V → ℕ) :
    mom w p - t*mom w (p+b) = (1-t*t)*mom d p := by
  have h : mom d (p+b+b) = mom d p := by
    apply Finset.sum_congr rfl
    intro σ _
    rw [chi_add,chi_add,mul_assoc (chi p σ) (chi b σ) (chi b σ),chi_sq,mul_one]
  rw [hw,mstep,mstep,h]
  ring

theorem delete (hz : 0<Z w) (hd : Ferro d) (hw : w = bond d t b) (p : V → ℕ) :
    mean w p-t*mean w (p+b) = (1-t*mean w b)*mean d p := by
  have h0 : Z w-t*mom w b=(1-t*t)*Z d := by
    simpa only [zero_add,Z] using remove hw 0
  have h := hz.ne'
  unfold mean
  field_simp [h,(zpos hd).ne']
  linear_combination Z w * Z d * remove hw p - Z w * mom d p * h0

theorem exact_cut (hz : 0<Z w) (hd : Ferro d) (hw : w = bond d t b) (p a : V → ℕ) :
    t*cov w p (a+b) = cov w p a + t*mean d a*cov w p b - (1-t*mean w b)*cov d p a := by
  unfold cov
  rw [←add_assoc p a b]
  linear_combination -delete hz hd hw (p+a) + mean w p * delete hz hd hw a + mean d a * delete hz hd hw p

/-- The same physical weight w is used for all retained terms. The
deleted covariance has a favourable sign for every finite spin product. -/
theorem cut (ht : 0<t) (lt : t<1) (hd : Ferro d)
    (hw : w = bond d t b) (p a : V → ℕ) :
    cov w p (a+b) ≤ cov w p b + t⁻¹*cov w p a := by
  have h : Ferro w := hw.symm ▸ Ferro.add _ _ ht.le lt hd
  apply le_of_mul_le_mul_left _ ht
  rw [exact_cut (zpos h) hd hw,mul_add,←mul_assoc t t⁻¹, mul_inv_cancel ht.ne', one_mul]
  have h1 := mul_le_mul_of_nonneg_left (interval h b).2 ht.le
  have signed := mul_nonneg (show 0≤1-t*mean w b by linarith) (gks hd p a)
  have h2 := mul_le_mul_of_nonneg_right (interval hd a).2 (gks h p b)
  linarith only [signed,mul_le_mul_of_nonneg_left h2 ht.le]

#print axioms remove
#print axioms delete
#print axioms exact_cut
#print axioms cut
end
end Ferro198
