import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace FilmBulk144

/-- Summing the monotone one-layer pressure increments from thickness two. -/
theorem allThickness (F : ℕ → ℝ)
    (h : ∀ j : ℕ, F 3-F 2 ≤ F (j+3)-F (j+2)) (k : ℕ) :
    F 2 + (k:ℝ)*(F 3-F 2) ≤ F (k+2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step := h k
    rw [Nat.cast_succ, add_mul, one_mul]
    change _ ≤ F (k+3)
    linarith

/-- Numerical input units are 10⁻¹⁵ throughout. -/
theorem bulkEnclosure (p₂ p₃ p torus : ℝ)
    (hs₂ : p₂ ≤ 760152092979251) (hs₃ : 765801996892347 ≤ p₃)
    (hlo : 3*p₃-2*p₂ ≤ p) (hhi : p ≤ torus) (ht : torus ≤ 783698813681877) :
    777101804718539 ≤ p ∧ p ≤ 783698813681877 := by
  constructor <;> linarith

#print axioms allThickness
#print axioms bulkEnclosure

end FilmBulk144
