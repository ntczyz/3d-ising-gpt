import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace AxisDiagonal135

/-- Each ordered transverse row has three choices for its longitudinal axis.
    When the two transverse exponents agree, the row is counted just once. -/
theorem row_split {R : Type*} [CommRing R] (row below tie : R)
    (transverse longitudinalTie : ℕ) :
    3*(transverse:R)*(row-below-tie) + (longitudinalTie:R)*tie =
      3*(transverse:R)*row -
        (3*(transverse:R)*below+(3*(transverse:R)-(longitudinalTie:R))*tie) := by ring

theorem leading_missing {a b c : ℕ} (h₁ : a ≤ b) (h₂ : b ≤ c) (miss : 7 < a+b) :
    12 ≤ a+b+c ∧ (a+b+c = 12 → a=4 ∧ b=4 ∧ c=4) ∧
    (a+b+c = 13 → (a=3 ∧ b=5 ∧ c=5) ∨ (a=4 ∧ b=4 ∧ c=5)) := by omega

theorem fourth_pole_transfer {R : Type*} [CommRing R] (q : R)
    (root : q^2 = -1) : 3*q^7*19 = -57*q := by
  calc
    _ = 57*(q^2)^3*q := by ring
    _ = _ := by rw [root]; ring

theorem recovered_next_pair (a b : ℚ) (h : 3*a + 3*b = 3013962423384) :
    a+b = 1004654141128 := by linarith

#print axioms row_split
#print axioms leading_missing
#print axioms fourth_pole_transfer
#print axioms recovered_next_pair
end AxisDiagonal135
