import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

namespace History84

/-- Rational form of the isotropic proposed critical equation in t = tanh K.
    The comparison only needs r = exp (2K) ≤ 5/3. -/
theorem screw_equation_fails (r t : ℝ) (hr : r ≤ 5 / 3)
    (ht : 0 ≤ t) (hchange : (r + 1) * t = r - 1) (hr1 : 1 ≤ r) :
    8 * t ^ 2 * (1 + t ^ 2) < (1 - t ^ 2) ^ 3 := by
  have ht4 : t ≤ 1 / 4 := by
    by_contra! h
    nlinarith [mul_pos (show 0 < r + 1 by linarith) (show 0 < t - 1 / 4 by linarith)]
  have hs : t ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1/4 - t by linarith) (show 0 ≤ 1/4 + t by linarith)]
  calc
    8 * t ^ 2 * (1 + t ^ 2) ≤ 8 * (1 / 4 : ℝ) ^ 2 * (1 + (1 / 4 : ℝ) ^ 2) := by gcongr
    _ < (1 - (1 / 4 : ℝ) ^ 2) ^ 3 := by norm_num
    _ ≤ (1 - t ^ 2) ^ 3 := by gcongr

theorem qiu_reported_endpoint : (18874999999514449 : ℚ) / 11930000000000000 < 5/3 := by norm_num

/-- One handle, with quadratic sign (-1)^(xy) and its four linear twists.
    Matching the four homology sectors forces all four coefficients. -/
theorem one_handle_weights (a b c d : ℚ)
    (h00 : a + b + c + d = 1) (h10 : a - b + c - d = 1)
    (h01 : a + b - c - d = 1) (h11 : -a + b + c - d = 1) :
    a = 1/2 ∧ b = 1/2 ∧ c = 1/2 ∧ d = -1/2 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

end History84

namespace History84

/-- Euler's equality and four sides per face on a free cubic grid.
    The hypotheses isolate the topological input from the algebra. -/
theorem cubic_genus_budget (L g F : ℤ)
    (euler : L ^ 3 - 3 * L ^ 2 * (L - 1) + F = 2 - 2 * g)
    (sides : 4 * F ≤ 2 * (3 * L ^ 2 * (L - 1))) :
    4 + L ^ 2 * (L - 3) ≤ 4 * g := by
  linarith

end History84
