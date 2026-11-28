import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open scoped BigOperators

namespace RadiusCheck19
-- x is the observed endpoint moment, e is the inserted bond moment.
-- Suppose the Lebowitz upper bound on their covariance is 2 u^2.
theorem shellStep (t x e joint u : ℝ) (ht : 0 ≤ t) (he : 0 ≤ e)
    (hc : joint-x*e ≤ 2*u^2) :
    (x+t*joint)/(1+t*e)-x ≤ 2*t*u^2 := by
  have h : 0 < 1+t*e := by positivity
  apply (sub_le_iff_le_add).2
  apply (div_le_iff h).2
  nlinarith [mul_nonneg ht (sub_nonneg.mpr hc),
    mul_nonneg (show 0≤2*t*u^2 by positivity) (mul_nonneg ht he)]

-- Six faces of the cube, two correlations, and log(1+t c)' ≤ t.
theorem surfaceSum {n : ℕ} (inc : ℕ → ℝ) (t u : ℝ)
    (h : ∀ i ∈ Finset.range n, inc i ≤ 2*t*u^2) :
    ∑ i ∈ Finset.range n, inc i ≤ n*(2*t*u^2) := by
  simpa using (Finset.sum_le_sum h)

theorem inverseSquare (r t a u : ℝ) (hr : 1 ≤ r) (ha : 0 ≤ a)
    (hu : 0 ≤ u) (bound : u*r^2 ≤ a) :
    24*t^2*(2*r+1)^2*u^2*r^2 ≤ 216*t^2*a^2 := by

  have h2 : (2*r+1)^2 ≤ 9*r^2 := by
    nlinarith [mul_nonneg (show 0≤r-1 by linarith) (show 0≤5*r+1 by linarith)]
  have h3 : (u*r^2)^2 ≤ a^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr bound) (show 0≤a+u*r^2 by positivity)]
  nlinarith [mul_nonneg (show 0≤24*t^2*u^2*r^2 by positivity) (sub_nonneg.mpr h2),
    mul_nonneg (show 0≤216*t^2 by positivity) (sub_nonneg.mpr h3)]

-- The correct surface extrapolants for R^{-1} and (R+1)^{-1} differ.
theorem extrapShift (r p a : ℝ) (hr : 0 < r) :
    ((2*r+1)*(p-a/(2*r+1))-(r+1)*(p-a/(r+1)))/r=p := by
  have h1 : r+1 ≠ 0 := by linarith
  have h2 : 2*r+1 ≠ 0 := by linarith
  field_simp [hr.ne',h1,h2]
  ring
-- Two ordered bounding spin configurations dominate all conditional
-- boundary laws coupled by the same attractive dynamics.
theorem bracketProduct (a b c d lo hi lo' hi' : ℝ)
    (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1)
    (hc : c=1 ∨ c= -1) (hd : d=1 ∨ d= -1)
    (la : lo≤a) (lc : lo≤c) (ua : a≤hi) (uc : c≤hi)
    (lb : lo'≤b) (ld : lo'≤d) (ub : b≤hi') (ud : d≤hi') :
    a*b-c*d ≤ (hi-lo)+(hi'-lo') := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> norm_num at * <;> linarith

-- Put n=log N, r asymptotic to N^(9/10). Floors and fixed shifts
-- change the constants in the analytic input but not either exponent.
theorem collarPower (n A B D E : ℝ) (hn : 0≤n) (hb : 0≤B)
    (collar : D ≤ A*Real.exp (-(9*n/10)/90000)+B*Real.exp (9*n/10-n))
    (surface : E ≤ Real.exp (-n)*D) :
    E ≤ (A+B)*Real.exp (-(1+1/100000)*n) := by
  have he : Real.exp (9*n/10-n) ≤ Real.exp (-n/100000) :=
    Real.exp_le_exp.mpr (by linarith)
  have hz : -(9*n/10)/90000 = -n/100000 := by ring
  rw [hz] at collar
  calc E ≤ Real.exp (-n)*D := surface
       _ ≤ Real.exp (-n)*((A+B)*Real.exp (-n/100000)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          nlinarith [mul_le_mul_of_nonneg_left he hb]
       _ = (A+B)*(Real.exp (-n)*Real.exp (-n/100000)) := by ring
       _ = _ := by rw [← Real.exp_add]; congr 2; ring
end RadiusCheck19

