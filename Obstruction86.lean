import Count59
import Mathlib.Analysis.SpecialFunctions.Exp
namespace Obstruction86
open Filter
open scoped Topology BigOperators

-- Normalize the lowest power of the distance to the singularity, and
-- the largest power m of the logarithm at that level. The variable x
-- below is minus the logarithm of the distance to the singularity.
theorem dominant_log {I J : Type*} (s : Finset I) (v : Finset J)
    (k j : I → ℕ) (h l : J → ℕ) (a : I → ℝ) (b : J → ℝ)
    (m : ℕ) (c A : ℝ) (g : ℝ → ℝ) (hc : c ≠ 0) (hA : A ≠ 0)
    (hg : Tendsto g atTop (𝓝 A)) :
    ¬ (∀ᶠ x : ℝ in atTop,
      c*g x^m +
        (∑ i ∈ s, a i * (x⁻¹)^(k i+1) * g x^(j i)) +
        (∑ i ∈ v, b i * (x^(l i)*Real.exp (-x)) *
          (Real.exp (-x))^(h i) * g x^(l i) * (x⁻¹)^m) = 0) := by
  have invlim : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have explim : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have small (i : I) : Tendsto (fun x : ℝ => a i * (x⁻¹)^(k i+1) * g x^(j i)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := a i)).mul (invlim.pow (k i+1))).mul (hg.pow (j i))
  have fast (i : J) : Tendsto (fun x : ℝ => b i * (x^(l i)*Real.exp (-x)) *
      (Real.exp (-x))^(h i) * g x^(l i) * (x⁻¹)^m) atTop (𝓝 0) := by
    simpa using (((((tendsto_const_nhds (x := b i)).mul
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (l i))).mul
      (explim.pow (h i))).mul (hg.pow (l i))).mul (invlim.pow m))
  have left := tendsto_finset_sum s (fun i _ => small i)
  have right := tendsto_finset_sum v (fun i _ => fast i)
  have total := (((tendsto_const_nhds (x := c)).mul (hg.pow m)).add left).add right
  intro van
  have zero : c*A^m = 0 := by
    simpa only [Finset.sum_const_zero,add_zero] using
      tendsto_nhds_unique total ((tendsto_const_nhds (x := (0:ℝ))).congr' (van.mono fun _ e => e.symm))
  exact (mul_ne_zero hc (pow_ne_zero _ hA)) zero
end Obstruction86
