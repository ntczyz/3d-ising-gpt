import Mirror150Renew

/-! Products of boundary channels in temporal order. -/
open Mirror150 Finset
open scoped Matrix BigOperators
noncomputable section
namespace Channel154
variable {X J : Type*} [Fintype J] [DecidableEq J]

def word (A : X → Sq J) : (n : ℕ) → (Fin n → X) → Sq J
  | 0, _ => 1
  | n+1, w => A (w 0) * word A n (Fin.tail w)

def Free [Fintype X] [DecidableEq X] (A : X → Sq J) (n : ℕ) : Prop :=
  ∀ c : (Fin n → X) → ℝ, (∑ w, c w • word A n w)=0 → ∀ w,c w=0

end Channel154

