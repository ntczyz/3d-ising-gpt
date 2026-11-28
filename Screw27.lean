import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
namespace Screw27
-- h has consecutive last two coefficients. Thus all heights occur and
-- (first coordinate, sum of last two coordinates, height) is unimodular.
def height (a c x y z : ℤ) := a*x+(c-1)*y+c*z
theorem coordinates (a c x y z : ℤ) :
    a*x+c*(y+z)-height a c x y z = y ∧
    height a c x y z-a*x-(c-1)*(y+z)=z := by
  unfold height
  constructor <;> ring
theorem inverse (a c x s h : ℤ) :
    height a c x (a*x+c*s-h) (h-a*x-(c-1)*s)=h := by unfold height; ring
theorem steps (a c x y z : ℤ) :
    height a c (x+1) y z = height a c x y z+a ∧
    height a c x (y+1) z = height a c x y z+(c-1) ∧
    height a c x y (z+1) = height a c x y z+c := by
  unfold height
  exact ⟨by ring, by ring, by ring⟩
theorem complement (h i : ℕ) (hi : h≤2*i) (hj : i<h) :
    (2*h-1)-(2*i+1)=2*h-2-2*i ∧ (2*h-1)-2*i < h := by omega
end Screw27

