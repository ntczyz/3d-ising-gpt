import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace StaircaseChains
noncomputable section

-- Labels 0,1,2 are the z,x,y directions; a step adds its label to x+2y.
theorem same_colour (v b i j : ℤ) (hi : 0 ≤ i ∧ i < 3) (hj : 0 ≤ j ∧ j < 3) :
    (v-b)%3 = (v+i-(b+j))%3 ↔ i=j := by omega

-- a=exp(2K), g=exp(2h); x is the incoming positive message ratio.
def step (a x : ℝ) := (a*x+1)/(x+a)
theorem step_bounds (a x : ℝ) (ha : 1 ≤ a) (hx : 0 < x) :
    1/a ≤ step a x ∧ step a x ≤ a := by
  have hp : 0<a := by linarith
  have hd : 0<x+a := by linarith
  have hh : 1≤a^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0≤a+1 by linarith)]
  unfold step
  constructor
  · apply (div_le_div_iff hp hd).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) hx.le]
  · apply (div_le_iff hd).mpr
    nlinarith

theorem ordered_step (a x y : ℝ) (ha : 1 ≤ a) (hx : 0<x) (hxy : x≤y) :
    step a x ≤ step a y := by
  unfold step
  apply (div_le_div_iff (by linarith) (by linarith)).mpr
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (show 0≤a+1 by linarith)) (sub_nonneg.mpr hxy)
  linarith only [show 0≤(a*y+1)*(x+a)-(a*x+1)*(y+a) by
                   convert h using 1; ring]

-- Relative spread (y/x)-1 is unchanged by a common external field factor.
theorem contract (a g x y : ℝ) (ha : 1≤a) (hg : 0<g) (hx : 0<x) (hy : x≤y) :
    step a (g*y)/step a (g*x)-1 ≤ ((a-1)/(a+1))*(y/x-1) := by
  have hy' : 0<y := lt_of_lt_of_le hx hy
  have h0 : 0≤(a-1)*(y-x) := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hy)
  have h1 : 0 ≤ (g*y+a)*(a*(g*x)+1) - (a+1)^2*(g*x) := by
    have h : 0 ≤ g*(y-x)*(a*(g*x)+1)+a*(g*x-1)^2 := by
      apply add_nonneg _ (by positivity)
      exact mul_nonneg (mul_nonneg hg.le (sub_nonneg.mpr hy)) (by positivity)
    convert h using 1; ring
  have hn := mul_nonneg h0 h1
  have heq : step a (g*y)/step a (g*x)-1 =
    ((a-1)*(a+1)*g*(y-x))/((g*y+a)*(a*(g*x)+1)) := by
    unfold step
    field_simp
    ring
  rw [heq, div_sub_one hx.ne', div_mul_div_comm]
  apply (div_le_div_iff (by positivity) (by positivity)).mpr
  nlinarith only [hn]

-- Multiplicative comparison for the observable (u*x+v)/(x+1).
-- Both possible orders of its two values are covered.
theorem observable (u v x y : ℝ) (hu : 0≤u) (hv : 0≤v) (hx : 0<x) (hy : x≤y) :
    (u*y+v)*(x+1)*x ≤ (u*x+v)*(y+1)*y ∧
    (u*x+v)*(y+1)*x ≤ (u*y+v)*(x+1)*y := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hy)
      (show 0≤u*x*y+v*x+v*y+v by have := hx.trans_le hy; positivity)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hy)
      (show 0≤u*x*y+u*x+u*y+v by have := hx.trans_le hy; positivity)]

theorem memory (t : ℝ) (ht : 0≤t) (e : ℕ → ℝ)
    (h : ∀ i, e (i+1) ≤ t * e i) (m : ℕ) : e m ≤ t^m * e 0 := by
  induction m with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ t * e n := h n
      _ ≤ t*(t^n*e 0) := mul_le_mul_of_nonneg_left ih ht
      _ = _ := by rw [pow_succ]; ring

open scoped BigOperators in
theorem partition_log_bound {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) (b : ℝ)
    (hp : 0 < ∑ s, p s) (hq : 0 < ∑ s, q s)
    (h : ∀ s, p s ≤ Real.exp b * q s) :
    Real.log (∑ s, p s) - Real.log (∑ s, q s) ≤ b := by
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset Ω)) (fun i _ => h i)
  rw [← Finset.mul_sum] at hh
  rw [← Real.log_div hp.ne' hq.ne']
  exact (Real.log_le_iff_le_exp (div_pos hp hq)).mpr ((div_le_iff hq).mpr hh)
end
end StaircaseChains
