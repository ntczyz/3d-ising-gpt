import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace StripKernel118

-- t=1 gives a^|h-k|; t=a*b gives a^max(h,k)*b^min(h,k).
def kernel (a t : ℝ) : ℕ → ℕ → ℝ
  | 0,k => a^k
  | h+1,0 => a^(h+1)
  | h+1,k+1 => t*kernel a t h k

theorem axes (a t : ℝ) (h : ℕ) : kernel a t h 0 = a^h := by
  cases h <;> rfl

-- The sum starts at depth zero; subtract a^k for the hidden depths 1,2,…
theorem transform (a t z : ℝ) (hp : 0≤a*z) (hq : a*z<1)
    (hn : a-t*z ≠ 0) (k : ℕ) :
    HasSum (fun h : ℕ => z^h*kernel a t h k)
      (a/(a-t*z)*a^k + ((1-a*z)⁻¹-a/(a-t*z))*(t*z)^k) := by
  induction k with
  | zero =>
    simpa [axes,←mul_pow,mul_comm,sub_add_cancel,add_sub_cancel] using
      (hasSum_geometric_of_lt_one hp hq)
  | succ k ih =>
    apply (hasSum_nat_add_iff' (f := fun h : ℕ => z^h*kernel a t h (k+1)) 1).mp
    have h := ih.mul_left (t*z)
    convert h using 1
    · funext n
      simp only [kernel,pow_succ]
      ring
    · simp only [Finset.sum_range_one,pow_zero,one_mul,kernel,pow_succ]
      field_simp [hn, ne_of_gt (sub_pos.mpr hq)]
      ring

theorem dimer_det (w p m : ℝ) :
    (2*(1+w^2)*p)*(2*(1+w^2)*m)-(2*(1-w^2)*p)*(2*(1-w^2)*m)
      = (4*w*p)*(4*w*m) := by ring

theorem covariance (a b pi : ℝ) (h d : ℕ) :
    (pi+(1/2-pi)*(a*b)^h)*a^d - (1/2)*a^h*a^(h+d) =
    pi*a^d+(1/2-pi)*b^h*a^(h+d)-(1/2)*a^(h+(h+d)) := by
  simp only [mul_pow,pow_add]
  ring

theorem channel_join (u v g h : ℝ) :
    (u+v)*(g+h)+(u-v)*(g-h)=2*(u*g+v*h) := by ring

theorem dilation_feedback {a b z pi : ℝ} (ha : 1-a*z≠0) (hb : 1-b*z≠0) :
    (1/2-pi)*(a*z/(1-a*z)-b*z/(1-b*z)) =
      (1/2-pi)*(a-b)*z/((1-a*z)*(1-b*z)) := by
  field_simp [ha,hb]
  ring

-- Clearing the new simple pole leaves only the scaled old residue.
theorem pole_residue (z beta p regular coef numer denom : ℝ)
    (hb : beta ≠ 0) (hd : denom ≠ 0) (hz : beta*z ≠ p) :
    (z-p/beta)*(regular+coef*numer/((beta*z-p)*denom)) =
      (z-p/beta)*regular + coef*numer/(beta*denom) := by
  field_simp [hb,hd,sub_ne_zero.mpr hz]
  ring

theorem residue_nonzero {coef numer beta denom : ℝ}
    (hc : coef ≠ 0) (hn : numer ≠ 0) (hb : beta ≠ 0) (hd : denom ≠ 0) :
    coef*numer/(beta*denom) ≠ 0 := div_ne_zero (mul_ne_zero hc hn) (mul_ne_zero hb hd)

end StripKernel118

