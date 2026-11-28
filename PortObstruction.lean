import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

namespace PortObstruction
def spin (b : Bool) : ℝ := if b then 1 else -1
-- Any spin-flip even log weight on three labelled terminals has an exact
-- constant and three pair coefficients. The weight need not be homogeneous.
theorem three_ports (f : Bool → Bool → Bool → ℝ)
    (symm : ∀ a b c, f (!a) (!b) (!c) = f a b c) :
    ∃ k j₁ j₂ j₃ : ℝ, ∀ a b c, f a b c =
      k+j₁*spin a*spin b+j₂*spin a*spin c+j₃*spin b*spin c := by
  let u := f true true true
  let v := f true true false
  let w := f true false true
  let z := f true false false
  refine ⟨(u+v+w+z)/4,(u+v-w-z)/4,(u-v+w-z)/4,(u-v-w+z)/4,?_⟩
  have h₀ := symm true true true
  have h₁ := symm true true false
  have h₂ := symm true false true
  have h₃ := symm true false false
  simp only [Bool.not_true,Bool.not_false] at h₀ h₁ h₂ h₃
  intro a b c
  cases a <;> cases b <;> cases c <;>
    simp [u,v,w,z,spin,h₀,h₁,h₂,h₃] <;> ring

-- If the contribution from uniform internal spins is u and the other
-- assignments add an error tending to zero, a strict product gap persists.
theorem gap_stable (lo hi e : ℝ) (he : |e|<(hi-lo)/2) :
    lo+e < hi-e := by
  have h' := (abs_lt.mp he).2
  linarith
end PortObstruction
