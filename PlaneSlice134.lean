import Mathlib.Algebra.BigOperators.Group.Finset

namespace PlaneSlice134

/-- Local version of the three distinct weak-axis cuts. Multiplication by
    x^(a+b+c) may be absorbed into the signed coefficient v. -/
theorem union_cell {R : Type*} [AddCommGroup R] (v : R) (a b c m : ℕ) :
    (if a ≤ m ∨ b ≤ m ∨ c ≤ m then v else 0) =
      (if a ≤ m then v else 0) + (if b ≤ m then v else 0) + (if c ≤ m then v else 0)
      - (if a ≤ m ∧ b ≤ m then v else 0) - (if b ≤ m ∧ c ≤ m then v else 0)
      - (if c ≤ m ∧ a ≤ m then v else 0) + (if a ≤ m ∧ b ≤ m ∧ c ≤ m then v else 0) := by
  by_cases ha : a ≤ m <;> by_cases hb : b ≤ m <;> by_cases hc : c ≤ m <;>
    simp [ha,hb,hc]

theorem reached (a b c m : ℕ) (h : a+b+c < 3*(m+1)) :
    a ≤ m ∨ b ≤ m ∨ c ≤ m := by omega

theorem first_missed (a b c m : ℕ) (ha : m<a) (hb : m<b) (hc : m<c)
    (h : a+b+c = 3*(m+1)) : a=m+1 ∧ b=m+1 ∧ c=m+1 := by omega

#print axioms union_cell
#print axioms reached
#print axioms first_missed
end PlaneSlice134
