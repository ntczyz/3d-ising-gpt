import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace PerronPath116

-- Positive two-slice four-functions inequality for the mixed terms.
theorem cross {x y u v : ℝ} (hx : 0<x) (hu : u≤x) (hv : v≤x)
    (hp : u*v ≤ x*y) : u+v ≤ x+y := by
  apply (mul_le_mul_left hx).mp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv), hp]
theorem marginal {a b c d A B C D : ℝ} (p : 0<a*D)
    (s0 : b*c≤a*d) (s1 : B*C≤A*D)
    (m0 : b*C≤a*D) (m1 : B*c≤a*D)
    (bc : 0≤B*C) (AD : 0≤a*d) :
    (b+B)*(c+C) ≤ (a+A)*(d+D) := by
  have prod := mul_le_mul s0 s1 bc AD
  have mix := cross p m0 m1 (show b*C*(B*c) ≤ a*D*(A*d) by nlinarith only [prod])
  linarith only [show (b+B)*(c+C) = b*c + B*C + (b*C+B*c) by ring,
    show (a+A)*(d+D) = a*d + A*D + (a*D+A*d) by ring, s0,s1,mix]

-- Conditional on a binary mediator, residual influences are nonnegative.
-- px,py are endpoint success probabilities, D0,D1 conditional covariances.
theorem path_step (s x0 x1 y0 y1 d0 d1 : ℝ)
    (hs : 0≤s) (ht : s≤1) (h0 : 0≤d0) (h1 : 0≤d1) :
    s*(1-s)*(x1-x0)*(y1-y0) ≤
      (1-s)*(d0+x0*y0)+s*(d1+x1*y1)-
      ((1-s)*x0+s*x1)*((1-s)*y0+s*y1) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht) h0,mul_nonneg hs h1]

theorem edge_influence (p q a : ℝ) (h : 0≤1-a) (hp : q≤p)
    (hq1 : q≤1) (odds : q*(1-p) ≤ a*p*(1-q)) :
    (1-a)*q*(1-q) ≤ p-q := by
  have pos := mul_nonneg h (mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq1))
  nlinarith only [pos, odds]

theorem variance_floor (p l : ℝ) (lo : l≤p) (hi : p≤1-l) :
    l*(1-l) ≤ p*(1-p) := by nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

theorem cross_ratio_gap {p q eps : ℝ} (gap : eps≤p-q) (e : 0≤eps)
    (hq : 0<q) (hp : p<1) (ord : q≤p) :
    1+4*eps ≤ p*(1-q)/(q*(1-p)) := by
  apply (le_div_iff (mul_pos hq (sub_pos.mpr hp))).2
  have hh : q*(1-p) ≤ 1/4 := by
    nlinarith [sq_nonneg (q-1/2),mul_nonneg (le_of_lt hq) (sub_nonneg.mpr ord)]
  nlinarith only [mul_nonneg e (sub_nonneg.mpr hh),gap]

-- The four mixed comparisons follow by applying the joint lattice inequality
-- to (x,0),(y,1) and (x,1),(y,0).
theorem sum_last {V : Type*} [Lattice V] (f : V × Bool → ℝ)
    (pos : ∀ x, 0 < f x)
    (lsm : ∀ x y, f x * f y ≤ f (x ⊓ y) * f (x ⊔ y)) (x y : V) :
    (f (x,false)+f (x,true))*(f (y,false)+f (y,true)) ≤
    (f (x⊓y,false)+f (x⊓y,true))*(f (x⊔y,false)+f (x⊔y,true)) := by
  apply marginal (mul_pos (pos _) (pos _))
  · exact lsm (x,false) (y,false)
  · exact lsm (x,true) (y,true)
  · exact lsm (x,false) (y,true)
  · exact lsm (x,true) (y,false)
  · exact (mul_pos (pos _) (pos _)).le
  · exact (mul_pos (pos _) (pos _)).le

theorem along_path (g : ℕ → ℝ) (δ : ℝ) (pos : 0≤δ) (base : 1≤g 0)
    (step : ∀ i, δ*g i≤g (i+1)) (n : ℕ) : δ^n ≤ g n := by
  induction n with
  | zero => simpa using base
  | succ n ih =>
    simpa [pow_succ,mul_comm] using (mul_le_mul_of_nonneg_left ih pos).trans (step n)

end PerronPath116



