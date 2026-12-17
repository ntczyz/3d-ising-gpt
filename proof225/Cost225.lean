import Quad223
set_option autoImplicit false
namespace Certificate225
open Real
noncomputable section

def cost (r θ : ℝ) := (1-r)*θ/(3*r*(θ-1))

theorem logLower (x : ℝ) (p : 0<x) : x-1≤x*log x := by
  have t := log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [log_inv] at t
  have v := mul_le_mul_of_nonneg_left t p.le
  rw [mul_sub,mul_inv_cancel p.ne'] at v
  linarith only [v]

theorem charge (r θ : ℝ) (p : 0<r) (l : r<1) (q : 1<θ) :
    -log r/(3*log θ)≤cost r θ := by
  have g : 0<θ-1 := sub_pos.mpr q
  rw [cost,div_le_div_iff (mul_pos (by norm_num) (log_pos q)) (by positivity)]
  have a := mul_le_mul_of_nonneg_right (logLower r p) g.le
  have b := mul_le_mul_of_nonneg_left (logLower θ (by linarith only [q]))
    (sub_nonneg.mpr l.le)
  linarith only [a,b]

theorem zero_price (r θ : ℝ) (p : 0<r) (l : r<1) (q : 1<θ) :
    ((1-r)/(1+r))^2≤cost r θ := by
  have g : 0<θ-1 := sub_pos.mpr q
  have u : 3*r*(1-r)≤(1+r)^2 := by nlinarith only [l,sq_nonneg r]
  have t : (1-r)*(θ-1)≤(1-r)*θ :=
    mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr l.le)
  rw [cost,div_pow,div_le_div_iff (by positivity) (by positivity)]
  have b := mul_le_mul u t (by have : 0<1-r := sub_pos.mpr l; positivity) (sq_nonneg _)
  linarith only [b]

theorem secant (p q a b E V r θ : ℝ) (pr : 0<r) (l : r<1) (t : 1<θ)
    (v : 3*(log θ/2)*V ≤ b-a) (e : q-p ≤ 3*(log θ/2)*E)
    (h : b-q ≤ -log r/2) (i : p≤a) : V-cost r θ ≤ E := by
  have j : V-E≤-log r/(3*log θ) :=
    (le_div_iff (mul_pos (by norm_num) (log_pos t))).mpr (by linarith only [v,e,h,i])
  linarith only [j,charge r θ pr l t]

theorem leftEdge (E V r θ : ℝ) (pr : 0<r) (l : r<1) (t : 1<θ)
    (e : 0≤E) (u : V=((1-r)/(1+r))^2) : V-cost r θ≤E := by
  linarith only [u,e,zero_price r θ pr l t]

#print axioms charge
#print axioms zero_price
#print axioms secant
#print axioms leftEdge
end
end Certificate225
