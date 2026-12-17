import Cubic227
set_option autoImplicit false
namespace Six227
open Infra226 Field223 Finset
noncomputable section
variable {n : ℕ} [NeZero n]

theorem actualIR (K h : ℝ) (f : 0<K) (p : 0<h) (u : Site n→ℝ)
    (ω : ℝ) (s : 0≤ω) (e : ∀i,lap (torus n K) u i=ω*u i) :
    (h/magnet n K h+ω)*variance univ (torus n K) (ray h (fun _=>1)) u≤∑i,(u i)^2 :=
  torusIR K h _ f (torusMass n K h f.le p).1 p (magnetEq n K h) u ω s e

theorem torusCap (K h : ℝ) (f : 0<K) (p : 0<h) (u : Site n→ℝ)
    (q : ℝ) (b : 0≤q) (d : q≤4) (e : ∀i,lap (torus n K) u i=K*q*u i) :
    q*variance univ (torus n K) (ray h (fun _=>1)) u≤5*∑i,(u i)^2 := by
  have g := torusMass n K h f.le p
  have t := term K (h/magnet n K h) q (div_nonneg p.le g.1.le) b d g.2
  have r := actualIR K h f p u (K*q) (mul_nonneg f.le b) e
  rcases le_total 0 (variance univ (torus n K) (ray h (fun _=>1)) u) with a | a
  · linarith only [r,mul_le_mul_of_nonneg_right t a]
  · exact (mul_nonpos_of_nonneg_of_nonpos b a).trans
      (mul_nonneg (by norm_num) (sum_nonneg fun _ _=>sq_nonneg _))

#print axioms actualIR
#print axioms torusCap
end
end Six227
