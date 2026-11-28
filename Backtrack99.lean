import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
namespace Backtrack99

def c (a u : ℝ) := 1+(2*a-1)*u^2
def b (a u : ℝ) := a*u
def delta (a u : ℝ) := (c a u)^2-4*(b a u)^2

-- Cancellation in the endpoint prefactor.
theorem amplitude (a u : ℝ) :
    (1-u^2)^2 - delta a u = 4*a*(a-1)*u^2*(1-u^2) := by
  unfold delta c b
  ring

-- If the normalized decay root is (1+e), its secular equation forces the
-- gain per step to start at order (a-1)^2 u^2.
theorem decay (a u e : ℝ)
    (hr : c a u*(1+e) - (b a u)^2*(1+e)^2 = 1) :
    e*(c a u-2*(b a u)^2-(b a u)^2*e)=(a-1)^2*u^2 := by
  calc
    _ = (c a u*(1+e) - (b a u)^2*(1+e)^2) -
       (c a u-(b a u)^2) := by ring
    _ = _ := by rw [hr]; unfold c b; ring

-- In the anisotropic regime, b marks each axial edge and t each transverse
-- edge. The free length of a single monotone axial run has two-sided
-- generating function (1-b²)/(1+b²-b*(w+w⁻¹)).
def kappa (b t : ℝ) := 1+b^2-4*t*(1-b^2)
theorem run_discriminant (b t : ℝ) :
    (kappa b t)^2 - 4*b^2 =
    (1-b^2)^2*(1+16*t^2)-8*t*(1+b^2)*(1-b^2) := by
  unfold kappa
  ring

theorem normalized_run_root (b t e : ℝ)
    (hr : kappa b t*(1+e)-b^2*(1+e)^2=1) :
    e*(kappa b t-2*b^2-b^2*e)=4*t*(1-b^2) := by
  calc
    _ = (kappa b t*(1+e)-b^2*(1+e)^2)-(kappa b t-b^2) := by ring
    _ = _ := by rw [hr]; unfold kappa; ring
end Backtrack99
