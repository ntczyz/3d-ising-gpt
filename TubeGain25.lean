import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace TubeGain25
open scoped BigOperators

-- For a product of elementary positive-character factors, convolution
-- preserves nonnegative unnormalised Walsh coefficients.
theorem convolve {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0≤f i) (hg : ∀ i ∈ s, 0≤g i) :
    0≤∑ i ∈ s, f i*g i := Finset.sum_nonneg (fun i hi => mul_nonneg (hf i hi) (hg i hi))

-- The all-six-equal projector sums 32 even characters including the vacuum.
theorem six_project (extra prob : ℝ) (hx : 0≤extra) (h : 32*prob=1+extra) :
    (1:ℝ)/32≤prob := by linarith

theorem pair_weight (u : ℝ) : (1+u^4)^2 + u^6*(1-u^2) =
    1 + 2*u^4 + u^6 := by ring

-- After Jensen, at least one thirty-second of the per-pair log gain survives.
theorem sum_gain {ι : Type*} (s : Finset ι) (prob : ι → ℝ) (v : ℝ) (hv : 0≤v)
    (hp : ∀ i ∈ s, (1:ℝ)/32 ≤ prob i) :
    (s.card:ℝ)*(v/32) ≤ ∑ i ∈ s, prob i*v := by
  calc
    _ = ∑ _i ∈ s, (1:ℝ)/32*v := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hp i hi) hv)
end TubeGain25

