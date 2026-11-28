import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace CriticalShell27
-- Weights n^(2/3), specified without real exponent casts.
theorem weight_ratio {n m v w : ℝ} (hm : 0≤m) (hn : 0≤n) (hw : 0≤w)
    (hnm : n≤(5/2)*m) (hv3 : v^3=n^2) (hw3 : w^3=m^2) :
    v ≤ (15/8)*w := by
  by_contra! h
  have h0 : 0 ≤ (15/8:ℝ)*w := by positivity
  have hc := pow_lt_pow_left h h0 (by decide : (3:ℕ)≠0)
  have hs := mul_nonneg (sub_nonneg.mpr hnm) (show 0≤(5/2:ℝ)*m+n by positivity)
  nlinarith [sq_nonneg m]

-- Once the odd-shell estimates are included, strong induction closes at all
-- radii. A finite initial segment bounds the small radii.
theorem all_radii (err wt : ℕ → ℝ) (B C : ℝ) (hBC : 16*B≤C)
    (initial : ∀ n<4, wt n*|err n|≤C)
    (ratio : ∀ n, 4≤n → wt n ≤ (15/8)*wt (n/2))
    (step : ∀ n, 4≤n → wt n*|err n| ≤ wt n*|err (n/2)|/2+B) :
    ∀ n, wt n*|err n|≤C := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n<4
    · exact initial n hs
    · have hn : 4≤n := by omega
      have hh := ih (n/2) (by omega)
      have ht := mul_le_mul_of_nonneg_right (ratio n hn) (abs_nonneg (err (n/2)))
      linarith [step n hn]
theorem integer_ratio (n : ℕ) (h : 4≤n) : 2*n≤5*(n/2) := by omega
open scoped BigOperators
-- At a fixed interpolation parameter, sum the two crossed pairings over
-- precisely the cut cap bonds. L is a uniform upper bound on a crossed G.
theorem cap_response {ι : Type*} (cap : Finset ι) (c a b f g : ι → ℝ) (L : ℝ)
    (h : ∀ i ∈ cap, c i ≤ a i*b i+f i*g i)
    (ha : ∀ i ∈ cap, a i ≤ L ∧ f i ≤ L)
    (hb : ∀ i ∈ cap, 0 ≤ b i ∧ b i ≤ L ∧ 0 ≤ g i ∧ g i ≤ L)
    (hL : 0 ≤ L) :
    ∑ i ∈ cap, c i ≤ cap.card*(2*L^2) := by
  calc
    _ ≤ ∑ _i ∈ cap, 2*L^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have h1 := mul_le_mul (ha i hi).1 (hb i hi).2.1 (hb i hi).1 hL
      have h2 := mul_le_mul (ha i hi).2 (hb i hi).2.2.2 (hb i hi).2.2.1 hL
      nlinarith [h i hi]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end CriticalShell27


