import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Infrared20
open scoped BigOperators

-- Each normal column in an n by n window must be hit; its projected
-- labels are distinct. The field xs stores labels of all cut bonds.
theorem separator (n : ℕ) (xs : Finset (Fin n × Fin n))
    (hits : ∀ i j, (i,j) ∈ xs) : xs.card = n^2 := by
  have h : xs=Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    exact hits x.1 x.2
  simp [h, pow_two]

-- A square face of n² equidistant terms in the sup-norm envelope.
theorem plane_plateau (n : ℝ) (hn : 1≤n) :
    (1/4:ℝ) ≤ n^2/(1+n)^2 := by
  apply (le_div_iff (sq_pos_of_pos (by linarith))).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0≤3*n+1 by linarith)]

-- End slices and central near-side strips share this one-dimensional sum.
theorem finite_geometric (q : ℝ) (n : ℕ) :
    (1-q)*(∑ k ∈ Finset.range n, q^k)=1-q^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring
theorem sum_bound (q : ℝ) (n : ℕ) (h0 : 0≤q) (h1 : q<1) :
    (∑ k ∈ Finset.range n, q^k) ≤ 1/(1-q) := by
  apply (le_div_iff (sub_pos.mpr h1)).2
  rw [mul_comm, finite_geometric]
  linarith [pow_nonneg h0 n]
theorem normal_bound (q : ℝ) (n : ℕ) (h0 : 0≤q) (h1 : q<1) :
    (n:ℝ)*q^n ≤ 1/(1-q) := by
  have hterm : ∀ k ∈ Finset.range n, q^n ≤ q^k := by
    intro k hk
    exact pow_le_pow_of_le_one h0 h1.le (Nat.le_of_lt (Finset.mem_range.mp hk))
  have hsum := Finset.sum_le_sum hterm
  simp at hsum
  exact hsum.trans (sum_bound q n h0 h1)
theorem pressure_rate (err h a n c : ℝ) (hn : 0<n) (seam : n*(3*a-h)≤c)
    (surface : n*err≤3*a-h) : err≤c/n^2 := by
  apply (le_div_iff (sq_pos_of_pos hn)).2
  nlinarith [mul_le_mul_of_nonneg_left surface hn.le]
end Infrared20
