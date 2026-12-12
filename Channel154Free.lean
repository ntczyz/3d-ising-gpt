import Channel154Vector
open Mirror150 Finset
open scoped Matrix BigOperators
noncomputable section
namespace Channel154
variable {X J : Type*} [Fintype J] [DecidableEq J]

def VectorFree [Fintype X] [DecidableEq X] (A : X → Sq J) (v : J → ℝ)
    (n : ℕ) : Prop :=
  ∀ c : (Fin n → X) → ℝ, (∑ w,c w • (word A n w *ᵥ v))=0 → ∀ w,c w=0

end Channel154

