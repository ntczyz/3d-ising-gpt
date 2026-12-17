import Merge222
import Bridge222
set_option autoImplicit false
namespace Rays222
open Real

def wide (A : ℝ→ℝ→Prop) (l h : ℝ) := ∃ n p, Thick A n p l h
variable {A B : ℝ→ℝ→Prop} {n : ℕ} {f : ℝ→ℝ} {p l h v r w k : ℝ}

theorem relabel (u : Thick A n p l h) (f : ∀ x y, A x y → B x y) : Thick B n p l h := by
  induction u with
  | leaf le hit => exact .leaf le (f _ _ hit)
  | join _ _ sep pre post L R => exact .join L R sep pre post

theorem gapBound (a : 0<v) (b : v<r) (t : r^2*(1+v^2)≤2*v^2) (q : 0<k)
    (o : k*v^2=w) : w*r⁻¹<k*r ∧ k*r-w*r⁻¹≤w*r⁻¹-w*r := by
  have g := a.trans b
  subst w
  refine ⟨?_,?_⟩
  · rw [←div_eq_mul_inv, div_lt_iff g]
    linarith only [mul_lt_mul_of_pos_left (mul_self_lt_mul_self a.le b) q]
  · apply (mul_le_mul_right g).mp
    rw [sub_mul,sub_mul,mul_assoc (k*v^2) r⁻¹ r,inv_mul_cancel g.ne']
    linarith only [mul_le_mul_of_nonneg_left t q.le]

theorem childBound (p : 0<r) (q : r<1) (a : 0<w) : w*r<w*r⁻¹ := by
  apply mul_lt_mul_of_pos_left _ a
  rw [←one_div, lt_div_iff p]
  nlinarith

theorem wide.extend (a : 0<v) (b : v<r) (c : r<1) (t : r^2*(1+v^2)≤2*v^2)
    (d : good f) (i : 0<w) (j : 0<k) (o : k*v^2=w) (m : l≤log (f (w*r)))
    (u : wide A l (log (f (w*r⁻¹)))) (z : wide A (log (f (k*r))) (log (f (k*r⁻¹)))) :
    wide A l (log (f (k*r⁻¹))) := by
  have g := a.trans b
  obtain ⟨p,q⟩ := gapBound a b t j o
  have e : w⁻¹*v^2=k⁻¹ := by rw [←o];field_simp;ring
  have T := (gapBound a b t (inv_pos.mpr i) e).2
  have J : (w*r⁻¹)⁻¹-(k*r)⁻¹≤(k*r)⁻¹-(k*r⁻¹)⁻¹ := by
    simpa only [mul_inv, inv_inv] using T
  have right := leftBridge d (by positivity) p (childBound g c j) J
  have left := logBridge d (by positivity) (childBound g c i) p q
  obtain ⟨_,_,X⟩ := u
  obtain ⟨_,_,Y⟩ := z
  exact ⟨_,_, Thick.join X Y (strictLog d (by positivity) p) (by linarith) right⟩

#print axioms relabel
#print axioms gapBound
#print axioms childBound
#print axioms wide.extend
end Rays222
