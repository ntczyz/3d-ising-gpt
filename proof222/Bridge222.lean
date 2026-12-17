import Mob222
set_option autoImplicit false
namespace Rays222
open Real
variable {f : ℝ→ℝ} {x y z v r w : ℝ}

theorem logBridge (k : good f) (u : 0<x) (p : x<y) (r : y<z) (q : z-y≤y-x) :
    log (f z)-log (f y)≤log (f y)-log (f x) := by
  have t := u.trans p
  have s := t.trans r
  have i := k.pos u
  have j := k.pos t
  have l := k.pos s
  have e := strictLog k t r
  rw [←log_div l.ne' j.ne',←log_div j.ne' i.ne']
  apply log_le_log (by positivity)
  apply (sub_le_sub_iff_right (1:ℝ)).mp
  have yy := sub_pos.mpr ((one_lt_div j).mpr
    (lt_of_not_ge (fun h=> (not_le.mpr e) (log_le_log l h))))
  obtain ⟨a,b,c,d,A,B,C,D,pd,m⟩ := k
  have h : (c*y+d)*(a*x+b) ≤ (c*z+d)*(a*y+b) :=
    mul_le_mul (add_le_add_right (mul_le_mul_of_nonneg_left r.le C) d)
      (add_le_add_right (mul_le_mul_of_nonneg_left p.le A.le) b)
      (by positivity) (by positivity)
  apply (mul_le_mul_right (show 0<(c*y+d)*(a*x+b) by positivity)).mp
  apply (mul_le_mul_of_nonneg_left h yy.le).trans
  rw [ratio A B C D m t s,ratio A B C D m u t]
  exact mul_le_mul_of_nonneg_left q (sub_nonneg.mpr pd.le)

theorem leftBridge (k : good f) (u : 0<x) (p : x<y) (r : y<z)
    (q : x⁻¹-y⁻¹≤y⁻¹-z⁻¹) :
    log (f y)-log (f x)≤log (f z)-log (f y) := by
  have t := u.trans p
  have s := t.trans r
  have a : z⁻¹<y⁻¹ := by simpa only [one_div] using one_div_lt_one_div_of_lt t r
  have b : y⁻¹<x⁻¹ := by simpa only [one_div] using one_div_lt_one_div_of_lt u p
  have k' := logBridge (flip k) (inv_pos.mpr s) a b q
  simp only [inv_inv,log_inv] at k'
  linarith

#print axioms logBridge
#print axioms leftBridge
end Rays222
