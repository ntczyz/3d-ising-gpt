import Gate165Interface
open Finset Classical Real
open scoped BigOperators
noncomputable section
namespace Grid165
open Gate165 Axis

variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
  [DecidableEq I] [DecidableEq J] [DecidableEq H]

theorem shared (e : Motion I J H) (K : ℝ) (m : Block I J H → Axis) :
    Z e K=(cosh K)^(3*Fintype.card (Site I J H))*2^Fintype.card (Site I J H)*
      ∑ z : State (Site I J H),∏ b,fromPairs (tanh K) (z ∘ layout e m b) := by
  rw [real_grid,axis_independent e K crossed m]
  exact congrArg (fun w => (cosh K)^(3*Fintype.card (Site I J H))*2^Fintype.card (Site I J H)*w)
    (glue (frame e m) (fun _ => fromPairs (tanh K)))

#print axioms shared
end Grid165
