import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Tube27

-- c is the independent column. X includes c, Y contains the y-bonds only.
theorem gains (c fx fy x y : ℝ) (hx : fx-c ≤ x) (hy : fy ≤ y) :
    fx+fy ≤ c+x+y := by linarith

theorem choose (xs ys : Finset ℝ) (hx : xs.Nonempty) (hy : ys.Nonempty)
    (X Y : ℝ) (ax : ∀ x∈xs, x≤X) (ay : ∀ y∈ys, y≤Y) :
    xs.max' hx+ys.max' hy ≤ X+Y :=
  add_le_add (ax _ (xs.max'_mem hx)) (ay _ (ys.max'_mem hy))

-- Global spin-flip for the last spin reverses all free bits. The same pair
-- update is obtained in both representatives by swapping its entries.
def mix (a b : ℝ) (l r : ℝ) := (a*l+b*r,b*l+a*r)
theorem flip (a b l r : ℝ) : mix a b r l = ((mix a b l r).2,(mix a b l r).1) := by
  simp [mix]; constructor <;> ring

-- One positive comparison step propagates a common relative budget,
-- including a final perturbation factor. Unlike subtraction, no cancellation.
theorem budget (a b z w l r D : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hz : z≤D*l) (hw : w≤D*r) :
    a*z+b*w ≤ D*(a*l+b*r) := by
  have h₁ := mul_le_mul_of_nonneg_left hz ha
  have h₂ := mul_le_mul_of_nonneg_left hw hb
  nlinarith
end Tube27

