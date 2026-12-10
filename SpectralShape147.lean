import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace SpectralShape147
def a (n : ℚ) := (n+1)*(3*n-1)
def b (n : ℚ) := -8+20*(n+1)*n+21*(n+1)*n*(n-1)+
    (14/3)*(n+1)*n*(n-1)*(n-2)

theorem moment_ratio (n : ℚ) :
    a n+a (n+2) = 2*a (n+1)+6 ∧
    b n+b (n+2)+a n*a (n+2) =
      2*b (n+1)+(a (n+1))^2+12*a (n+1)+(2*n^2+38*n+87) := by
  constructor
  · unfold a
    ring
  · unfold a b
    ring

end SpectralShape147
#print axioms SpectralShape147.moment_ratio

namespace SpectralShape147
def diff (f : ℚ → ℚ) (x : ℚ) := f (x+1)-f x

/-- The coefficient of the fourth raw moment about the bare propagation
rate comes only from the fourth forward difference of the fourth-order jet. -/
theorem fourth_shape (n : ℚ) :
    diff (diff a) n = 6 ∧ diff (diff (diff a)) n = 0 ∧
    diff (diff (diff (diff a))) n = 0 ∧ diff (diff (diff (diff b))) n = 112 := by
  unfold diff a b
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem excess : (112 : ℚ)/6^2-3=1/9 := by norm_num
end SpectralShape147
#print axioms SpectralShape147.fourth_shape
#print axioms SpectralShape147.excess
