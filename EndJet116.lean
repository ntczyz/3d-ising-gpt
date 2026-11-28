import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
namespace EndJet116
open Finset BigOperators

theorem log_square (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    Real.log (a*d/(b*c)) = Real.log a - Real.log b - Real.log c + Real.log d := by
  rw [Real.log_div (mul_ne_zero ha.ne' hd.ne') (mul_ne_zero hb.ne' hc.ne'),
      Real.log_mul ha.ne' hd.ne',Real.log_mul hb.ne' hc.ne']
  ring

theorem average_lower {ι : Type*} (s : Finset ι) (u : ι → ℝ) (b : ℝ)
    (hn : 0 < (s.card : ℝ)) (h : ∀ i ∈ s, b ≤ u i) :
    b/4 ≤ (∑ i∈s, u i)/(4*(s.card:ℝ)) := by
  have hs := sum_le_sum h
  simp only [sum_const, nsmul_eq_mul] at hs
  apply (le_div_iff (by linarith : 0 < 4*(s.card:ℝ))).2
  nlinarith only [hs]

-- With fixed sum normalization, M(0) annihilates any input discrepancy.
theorem gain_order {ι : Type*} (s : Finset ι) (B e : ι → ℝ) (z c : ℝ) (k : ℕ)
    (h : ∑ i∈s, e i = 0) :
    (∑ i∈s, (c+z*B i)*(z^k*e i)) = z^(k+1)*(∑ i∈s, B i*e i) := by
  calc
    _ = ∑ i∈s, ((c*z^k)*e i + z^(k+1)*(B i*e i)) := by
      apply sum_congr rfl; intro i _; ring
    _ = _ := by rw [sum_add_distrib,←mul_sum,←mul_sum,h]; ring

theorem quotient_order (a b c d e f t : ℝ) (k : ℕ)
    (hc : c ≠ 0) (hd : d ≠ 0) (x : a-b=t^k*e) (y : c-d=t^k*f) :
    a/c-b/d = t^k*(e*d-b*f)/(c*d) := by
  field_simp [hc,hd]
  linear_combination d*x-b*y
end EndJet116


