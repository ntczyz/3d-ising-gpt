import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace WiredEndpoints
-- X and Y each index N^2(N-1) edges. Index Z accounts for the remaining edges.
-- The domain comparison is an explicit input, so the result also applies to
-- other shapes if all the edge increments admit the same local domination.
theorem surfaceBudget {I J : Type*} [Fintype I] [Fintype J]
    (x y C : ℝ) (a b : I → ℝ) (z : J → ℝ)
    (hx : ∀ i, x ≤ a i) (hy : ∀ i, y ≤ b i) (hz : ∀ j, 0 ≤ z j)
    (cap : (∑ i, a i)+(∑ i, b i)+(∑ j, z j) ≤ C) :
    (Fintype.card I : ℝ)*(x+y) ≤ C := by
  have hx' := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hx i)
  have hy' := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hy i)
  have hz' := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hz j)
  simp at hx' hy'
  rw [mul_add]
  linarith

-- The first fixed boundary spin is unbiased, and each of the remaining
-- conditional probabilities of + is at most h/2.
theorem pin_budget (b : ℕ) (h : ℝ) (hh : 0 ≤ h) (pr : ℕ → ℝ)
    (first : pr 0 = 1) (step : ∀ k < b, pr (k+1) ≤ h * pr k) :
    pr b ≤ h^b := by
  induction b with
  | zero => simp [first]
  | succ b ih =>
    rw [pow_succ, mul_comm]
    exact le_trans (step b (Nat.lt_succ_self b))
      (mul_le_mul_of_nonneg_left (ih (fun k hk => step k (Nat.lt_trans hk (Nat.lt_succ_self b)))) hh)

-- For N≥2 each direction contributes N²(N−1) edges; there are
-- N³−(N−2)³ boundary vertices.
theorem cube_ratio (N : ℝ) (hN : 2 ≤ N) :
    (N^3-(N-2)^3-1)/(N^2*(N-1)) ≤ 6/N := by
  have hn : 0 < N := by linarith
  have hm : 0 < N-1 := by linarith
  apply (div_le_div_iff (mul_pos (sq_pos_of_pos hn) hm) hn).2
  nlinarith [mul_nonneg hn.le (show 0 ≤ 6*N-7 by linarith)]

-- Converting an observed log gap back to an ordinary correlation gap.
theorem undoLog (t l u : ℝ) (ht : 0 ≤ t) (hl : 0 ≤ l)
    (h : l ≤ u) (hu : u ≤ 1) :
    t*(u-l) ≤ (1+t)*(Real.log (1+t*u)-Real.log (1+t*l)) := by
  have hp : 0 < 1+t*l := by linarith [mul_nonneg ht hl]
  have hq : 0 < 1+t*u := by linarith [mul_nonneg ht (hl.trans h)]
  have hi := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [Real.log_div hp.ne' hq.ne'] at hi
  have hh := (le_div_iff hq).1 (show Real.log (1+t*l)-Real.log (1+t*u)+1 ≤ (1+t*l)/(1+t*u) by linarith)
  have inc := Real.log_le_log hp (show 1+t*l ≤ 1+t*u by linarith [mul_nonneg ht (sub_nonneg.mpr h)])
  nlinarith [mul_nonneg (show 0≤(1+t)-(1+t*u) by nlinarith [mul_nonneg ht (sub_nonneg.mpr hu)]) (sub_nonneg.mpr inc)]
end WiredEndpoints
