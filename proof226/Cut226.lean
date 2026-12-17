import Quad223
set_option autoImplicit false
namespace Infra226
open Finset

theorem majorant (s u m b : ℝ) (p : 0≤m) (a : u≤s → m≤b) :
    s*m≤u*m+max (s-u) 0*b := by
  rcases le_total u s with k|k
  · rw [max_eq_left (sub_nonneg.mpr k)]
    linarith only [mul_le_mul_of_nonneg_left (a k) (sub_nonneg.mpr k)]
  · rw [max_eq_right (sub_nonpos.mpr k),zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_right k p

theorem cut {I : Type*} (S : Finset I) (u μ C B : I→ℝ) (s D d : ℝ)
    (a : ∑i∈S,μ i=D) (w : ∑i∈S,u i*μ i=6*d) (p : ∀i∈S,0≤μ i)
    (h : ∀i∈S,u i≤s → μ i+B i≤C i) :
    s*D+(∑i∈S,max (s-u i) 0*B i)≤6*d+∑i∈S,max (s-u i) 0*C i := by
  rw [←a,←w,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro i j
  have t := majorant s (u i) (μ i) (C i-B i) (p i j)
    (fun g=>le_sub_iff_add_le.mpr (h i j g))
  linarith only [t]

theorem scaleBound (D d π : ℝ) (h : 0≤D) (b : 25/8 ≤ π)
    (k : 4*D^2*D≤6*d+5*D^3/π) : 2*D^3≤5*d := by
  have t : 5*D^3/π≤8/5*D^3 := by
    rw [div_le_iff (by linarith only [b])]
    linarith only [mul_le_mul_of_nonneg_right b (pow_nonneg h 3)]
  linarith only [k,t]

theorem jacobian (x y z : ℝ) (xp : 0≤x) (yp : 0≤y) (zp : 0≤z)
    (s : x+y+z≤1) : 1-(x+y+z)≤(1-x)*(1-y)*(1-z) := by
  have h : 0≤1-z := by linarith
  linarith only [mul_nonneg (mul_nonneg xp yp) h,mul_nonneg (add_nonneg xp yp) zp]

theorem sphere (u D J : ℝ) (l : D^2≤1) (h : 0<J)
    (v : u^2≤1) (a : 1-D^2*u^2≤J^2) :
    (1-u^2)/J≤Real.sqrt (1-u^2) := by
  have p := sub_nonneg.mpr v
  have y := Real.sqrt_nonneg (1-u^2)
  have k := Real.sq_sqrt p
  have g : Real.sqrt (1-u^2)≤J := by
    nlinarith only [y,h,a,k,mul_le_mul_of_nonneg_right l (sq_nonneg u)]
  rw [div_le_iff h]
  linarith only [k,mul_le_mul_of_nonneg_left g y]

#print axioms majorant
#print axioms cut
#print axioms scaleBound
#print axioms jacobian
#print axioms sphere
end Infra226
