import Mathlib.Data.Matrix.Basic
namespace Projection130
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
inductive Grow : Finset (X × Y) → Prop
  | single (p : X × Y) : Grow {p}
  | add {s : Finset (X × Y)} (old : Grow s) (p : X × Y)
      (step : p.1 ∈ s.image Prod.fst ∨ p.2 ∈ s.image Prod.snd) : Grow (insert p s)

theorem projection_count (s : Finset (X × Y)) (g : Grow s) :
    (s.image Prod.fst).card + (s.image Prod.snd).card ≤ s.card+1 := by
  induction g with
  | single p => simp
  | @add s _g p step ih =>
    by_cases hp : p∈s
    · simpa [Finset.insert_eq_of_mem hp] using ih
    · rw [Finset.card_insert_of_not_mem hp,Finset.image_insert,Finset.image_insert]
      have h1 := Finset.card_insert_le p.1 (s.image Prod.fst)
      have h2 := Finset.card_insert_le p.2 (s.image Prod.snd)
      rcases step with h|h <;> rw [Finset.insert_eq_of_mem h] <;> omega

-- Transitions on one finite coordinate line with plus outside both ends.
def walls : Bool → List Bool → Nat
  | s, [] => if s then 1 else 0
  | s, t::ts => (if s=t then 0 else 1)+walls t ts

theorem returns (s : Bool) (bits : List Bool) :
    (if s then 1 else 0) ≤ walls s bits := by
  induction bits generalizing s with
  | nil => rfl
  | cons t ts ih =>
    cases s <;> cases t <;> simp [walls]; exact ih true
theorem line_boundary (bits : List Bool) (hit : true∈bits) : 2≤walls false bits := by
  induction bits with
  | nil => simp at hit
  | cons t ts ih =>
    cases t
    · simpa [walls] using ih (by simpa using hit)
    · have h := returns true ts; simp [walls] at *; omega
end Projection130

