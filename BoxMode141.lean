import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace BoxMode141

/-- A shape occupying k sites along an axis has this many embeddings. -/
def translations (n k : ℕ) : ℤ := ↑(n+1-k)

theorem exact_width (n k : ℕ) :
    translations (n+2) k - 2*translations (n+1) k + translations n k =
      if k=n+2 then 1 else 0 := by
  unfold translations
  split <;> omega

theorem perimeter (a b : ℚ) :
    (3/8)*((a-1)*(b-2)+(a-2)*(b-1))-(3/4)*(a-2)*(b-2)
      = (3/8)*(a+b-4) := by ring

theorem angular (x y : ℚ) :
    (x^2*y^6/8+x^4*y^4/4) + (x^6*y^2/8+x^4*y^4/4)
      - 3*x^4*y^4/4 = x^2*y^2*(x^2-y^2)^2/8 := by ring

theorem quadratic_bulk :
    (1/16+1/8:ℚ) + (1/16+1/8) + 9/16 + 1/16 + 1/16 = 17/16 := by norm_num

#print axioms exact_width
#print axioms perimeter
#print axioms angular
#print axioms quadratic_bulk
end BoxMode141
