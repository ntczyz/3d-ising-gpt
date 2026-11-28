import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

namespace PlanarCubes
def Z (t : ℝ) := 1+6*t^4+16*t^6+9*t^8
def C (t : ℝ) := t+2*t^3+12*t^5+14*t^7+3*t^9
def D (t : ℝ) := 2*t^2+6*t^4+14*t^6+10*t^8
def E (t : ℝ) := 2*t^2+4*t^4+20*t^6+4*t^8+2*t^10
theorem face_pfaffian (t : ℝ) : E t*Z t=2*(C t)^2-(D t)^2 := by
  unfold E Z C D
  ring

theorem ladder_root (c d s : ℝ) (hs : s^2=(1-d^2)^2+4*c^4) :
    let l := (1+d^2+s)/2
    (l-1)*(l-d^2)=(c^2)^2 := by
  dsimp only
  calc
    _ = (s^2-(1-d^2)^2)/4 := by ring
    _ = _ := by rw [hs]; ring
end PlanarCubes
