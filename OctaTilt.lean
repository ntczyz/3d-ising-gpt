import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OctaTilt
-- a,b,c,d correspond to 00,01,10,11. The source weight with both
-- endpoints present is at least k times the one with both absent.
theorem pair_tilt (a b c d k z : ℝ) (hk : 0≤k) (hk' : k≤1)
    (hz : 0≤z) (hz' : z≤1) (hb : 0≤b) (hc : 0≤c) (hd : k*a≤d) :
    (1+k)*(a+z*b+z*c+z^2*d) ≤ (1+k*z^2)*(a+b+c+d) := by
  have h1 : 0≤1-z^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hz') (show 0≤1+z by linarith)]
  have h2 : 0≤1-k*z := by nlinarith [mul_nonneg hk (sub_nonneg.mpr hz')]
  nlinarith [mul_nonneg h1 (sub_nonneg.mpr hd),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hz') h2) (add_nonneg hb hc)]

theorem all_pairs (g : ℝ) (hg : 0≤g) (v : ℕ → ℝ)
    (h : ∀ i, v (i+1)≤g*v i) (m : ℕ) : v m ≤ g^m*v 0 := by
  induction m with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ g*v n := h n
      _ ≤ g*(g^n*v 0) := mul_le_mul_of_nonneg_left ih hg
      _ = _ := by rw [pow_succ]; ring

-- If z^d times the retained mass is bounded by the tilted mass, taking
-- logarithms gives the explicit obstruction, with no asymptotic step.
theorem cutoff_cost (f low z g : ℝ) (d m : ℕ)
    (hf : 0<f) (hl : 0<low) (hz : 0<z) (hg : 0<g)
    (h : z^d*low≤g^m*f) :
    d*Real.log z-m*Real.log g ≤ Real.log f-Real.log low := by
  have hlog := Real.log_le_log (mul_pos (pow_pos hz _) hl) h
  rw [Real.log_mul (pow_pos hz _).ne' hl.ne', Real.log_mul (pow_pos hg _).ne' hf.ne',
    Real.log_pow,Real.log_pow] at hlog
  linarith
end OctaTilt
