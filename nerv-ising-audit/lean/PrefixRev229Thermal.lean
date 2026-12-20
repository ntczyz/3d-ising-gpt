import PrefixRev229First

open Cubic ColumnAudit Filter Real Topology Set
noncomputable section
namespace Rev229

def TranslationLaw : Prop :=
  ∀ u b : ℝ, HasPower (gain onset) u → HasPower (energyGain onset) b →
    b < u ∧
    Tendsto (fun t => Real.log t / Real.log (balanced t)) (𝓝[>] 0) (𝓝 (u-b)) ∧
    (∀ ξ m χ : ℝ → ℝ,
      Matches (gain onset) balanced ξ (-1/3) 0 →
      Matches (gain onset) balanced m 1 (-1) →
      Matches (gain onset) balanced χ 1 (-2) →
      HasPower ξ (-(u/(3*(u-b)))) ∧ HasPower m ((u-1)/(u-b)) ∧
        HasPower χ (-((2-u)/(u-b)))) ∧
    ∀ C : ℝ → ℝ, Matches (gain onset) balanced (fun t => t^2 * C t) 1 0 →
      HasPower C (-(2 - u/(u-b)))

theorem takeTranslation : Supply → TranslationLaw := by
  intro src u b hw he
  have g := (takeIndex src u b hw he).2.2.2.2
  have a : b < u := by linarith only [g]
  have r := takeSeventh src
  have h := balancedLimit r
  have w := exactThermalMatch r
  refine ⟨a,?_,fun _ _ _ => thermal_indices hw he h w a,fun _ => heat_from_match hw he h w a⟩
  exact (same_limit_iff w).mpr ((hw.2.comp h).sub (he.2.comp h))

#print axioms takeTranslation

end Rev229
