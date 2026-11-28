import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

namespace VisibleDiamonds11
-- Axis labels live in Z/3: x=1, y=2, z=0. Start at a visible midpoint
-- of the old block (a,b), advance via i or j, and end at the midpoint
-- of the next block (c,d). The synchronized backbone advances by b,c.
def label (i : Fin 3) : Int := (i.val : Int)
def square (a b c d i j : Fin 3) : Prop :=
  i ≠ j ∧
  (label a-label b+label i-label b)%3 ≠ 0 ∧
  (label a-label b+label j-label b)%3 ≠ 0 ∧
  (label a-label b+label i+label j-label b-label c)%3 =
     (label c-label d)%3
instance (a b c d i j : Fin 3) : Decidable (square a b c d i j) := by
  unfold square; infer_instance
def samePlane (a b c d : Fin 3) := (a=c ∧ b=d) ∨ (a=d ∧ b=c)
instance (a b c d : Fin 3) : Decidable (samePlane a b c d) := by
  unfold samePlane; infer_instance
theorem visible_square_iff : ∀ a b c d i j : Fin 3,
    a ≠ b → c ≠ d →
    (square a b c d i j ↔ samePlane a b i j ∧ samePlane a b c d) := by native_decide

-- Choosing an edge-disjoint family of unit faces yields independent
-- binary choices inside the nonnegative even-subgraph expansion.
theorem face_factor (t : ℝ) (l : List Bool) :
    l.foldr (fun keep s => if keep then s+t^4*s else s) 1 =
      (1+t^4)^(l.count true) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    cases b <;> simp only [List.foldr_cons, Bool.false_eq_true, if_false, if_true, ih]
    · simp [List.count_cons]
    · simp [List.count_cons,Nat.add_comm 1,pow_succ]; ring
end VisibleDiamonds11
