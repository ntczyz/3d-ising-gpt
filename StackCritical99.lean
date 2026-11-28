import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Filter Topology
namespace StackCritical99

-- The finite index R may depend on the proposed lower bound, and the
-- positive neighbourhood may depend on R. No uniform derivative estimate.
theorem divergent_right_quotient_local {I : Type*} (f : I → ℝ → ℝ) (F : ℝ → ℝ)
    (M : I → ℝ)
    (dom : ∀ R, ∀ᶠ z in 𝓝[>] (0 : ℝ), f R z ≤ F z)
    (slopes : ∀ R, Tendsto (fun z => f R z / z) (𝓝[>] (0 : ℝ)) (𝓝 (M R)))
    (unbounded : ∀ A : ℝ, ∃ R, A < M R) :
    Tendsto (fun z => F z / z) (𝓝[>] (0 : ℝ)) atTop := by
  apply tendsto_atTop.2
  intro A
  obtain ⟨R,hR⟩ := unbounded A
  have h1 := (slopes R).eventually (lt_mem_nhds hR)
  have h2 : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < z := self_mem_nhdsWithin
  filter_upwards [h1,h2,dom R] with z hz hpos hle
  exact le_trans (le_of_lt hz) (div_le_div_of_nonneg_right hle hpos.le)

theorem divergent_right_quotient {I : Type*} (f : I → ℝ → ℝ) (F : ℝ → ℝ)
    (M : I → ℝ) (dom : ∀ R z, 0 < z → f R z ≤ F z)
    (slopes : ∀ R, Tendsto (fun z => f R z / z) (𝓝[>] (0 : ℝ)) (𝓝 (M R)))
    (unbounded : ∀ A : ℝ, ∃ R, A < M R) :
    Tendsto (fun z => F z / z) (𝓝[>] (0 : ℝ)) atTop := by
  apply divergent_right_quotient_local f F M _ slopes unbounded
  intro R
  have h : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < z := self_mem_nhdsWithin
  filter_upwards [h] with z hz
  exact dom R z hz
end StackCritical99
