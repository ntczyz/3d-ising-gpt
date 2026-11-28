import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CriticalHidden102
open BigOperators

theorem curvature (g : ℕ → ℝ) (c z : ℝ) (hc : 0≤c)
    (hz : 0≤z) (inside : z<1)
    (lower : ∀ n : ℕ, c≤((n:ℝ)+2)^2*g (n+2))
    (hs : Summable (fun n : ℕ => ((n:ℝ)+2)*((n:ℝ)+1)*g (n+2)*z^n)) :
    c/2/(1-z) ≤ ∑' n : ℕ, ((n:ℝ)+2)*((n:ℝ)+1)*g (n+2)*z^n := by
  have ge := summable_geometric_of_lt_one hz inside
  have each (n : ℕ) : c/2*z^n ≤ ((n:ℝ)+2)*((n:ℝ)+1)*g (n+2)*z^n := by
    have np : 0≤(n:ℝ) := Nat.cast_nonneg _
    have h := lower n
    have gg : 0≤g (n+2) := nonneg_of_mul_nonneg_right (hc.trans h) (by positivity)
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hz _)
    nlinarith [mul_nonneg (mul_nonneg np (by linarith : 0≤(n:ℝ)+2)) gg]
  have tt := tsum_le_tsum each (ge.mul_left (c/2)) hs
  simpa [tsum_mul_left,tsum_geometric_of_lt_one hz inside,div_eq_mul_inv] using tt

-- Once a bounded finite prefix is removed, an ε-bounded tail cannot
-- contribute more than ε to (1-z)H(z), uniformly in 0≤z<1.
theorem tail_bound (g : ℕ → ℝ) (N : ℕ) (e z : ℝ)
    (hz : 0≤z) (inside : z<1) (hn : ∀ n, g (n+N)≤e) (ep : 0≤e)
    (sum : Summable (fun i : ℕ => g i*z^i)) :
    (1-z)*(∑' i, g i*z^i) ≤
      (1-z)*(∑ i∈Finset.range N, g i*z^i)+e := by
  have ge := summable_geometric_of_lt_one hz inside
  have term (i : ℕ) : g (i+N)*z^(i+N) ≤ e*z^i := by
    calc
      _ ≤ e*z^(i+N) := mul_le_mul_of_nonneg_right (hn i) (pow_nonneg hz _)
      _ ≤ _ := by
        rw [pow_add,←mul_assoc]
        simpa using mul_le_mul_of_nonneg_left (pow_le_one N hz inside.le)
          (mul_nonneg ep (pow_nonneg hz i))
  have tail := (summable_nat_add_iff (f := fun i : ℕ => g i*z^i) N).2 sum
  have upper := tsum_le_tsum term tail (ge.mul_left e)
  rw [tsum_mul_left,tsum_geometric_of_lt_one hz inside] at upper
  rw [←sum_add_tsum_nat_add N sum,mul_add]
  apply add_le_add_left
  have nz : 1-z≠0 := by linarith
  calc
    _ ≤ (1-z)*(e*(1-z)⁻¹) := mul_le_mul_of_nonneg_left upper (by linarith)
    _ = e := by field_simp

end CriticalHidden102
