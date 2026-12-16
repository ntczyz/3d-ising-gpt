import Return189
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity

/-! Cubic first-exit contribution. The finite Green-function bound uses
kernel reduction of integer inequalities, not a native arithmetic oracle. -/
namespace Lens190
open Finset Return189
open scoped BigOperators
noncomputable section

theorem decompose (f c s : ℝ) (r : ℕ) (h : s*(r+1)=2*c) :
    (r+1)*(4*(2*f/3-c)-4*(s-1)) =
    (r+1)*(8*f/3+4)-4*(r+3)*c := by
  linear_combination -4*h

theorem disjoint_sides (left right both : ℕ) (symmetry : left=right) :
    left+right+both+both=2*(left+both) := by omega

theorem axial (r a b : ℕ) :
    ((r+1).choose (a+1))*(a+1)*b=(r+1)*(r.choose a)*b := by
  exact congrArg (fun v => v*b) (Nat.succ_mul_choose_eq r a).symm

def u : ℕ := 109^2
def v : ℕ := 500^2
def den : ℕ := 10^15
def lo : ℕ := 1191465240760353
def hi : ℕ := 1191465240760354
def radLo : ℕ := 899946665086326
def radHi : ℕ := 899946665086327
def poly : ℕ → ℕ
  | 0 => 0
  | k+1 => poly k*v+Return189.row k (k+1)*u^k

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem green_finite :
    lo*v^44 ≤ den*poly 45 ∧
    den*((v-9*u)*poly 45+(9*u)^45) ≤ hi*(v-9*u)*v^44 := by decide

theorem rad_finite :
    (radLo^2)*v ≤ den^2*(v-4*u) ∧ den^2*(v-4*u) ≤ radHi^2*v := by decide

def short (t g s : ℝ) :=
  t*(5+8/(3*t^2)*(1-1/g)-4/s-16/(1+s)+4*t^2/(1-t^2))

theorem short_mono {t g h s w : ℝ} (a : 0<t) (b : 0<g) (c : 0<s)
    (d : g≤h) (e : s≤w) : short t g s ≤ short t h w := by
  have i := one_div_le_one_div_of_le b d
  have j := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤4) c e
  have k := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤16)
    (show 0<1+s by linarith) (add_le_add_left e 1)
  have l := mul_le_mul_of_nonneg_left (sub_le_sub_left i 1) (show 0≤8/(3*t^2) by positivity)
  unfold short
  apply mul_le_mul_of_nonneg_left _ a.le
  linarith

theorem short_certificate (g s : ℝ)
    (ga : 1191465240760353/10^15 ≤ g) (gb : g ≤ 1191465240760354/10^15)
    (sa : 899946665086326/10^15 ≤ s) (sb : s ≤ 899946665086327/10^15) :
    29443745650497/10^14 < short (109/500) g s ∧
    short (109/500) g s < 29443745650499/10^14 := by
  have x := short_mono (t:=109/500) (by norm_num) (by norm_num) (by norm_num) ga sa
  have pg : 0<g := lt_of_lt_of_le (by norm_num) ga
  have ps : 0<s := lt_of_lt_of_le (by norm_num) sa
  have y := short_mono (t:=109/500) (by norm_num) pg ps gb sb
  constructor
  · apply lt_of_lt_of_le _ x
    norm_num [short]
  · apply lt_of_le_of_lt y
    norm_num [short]

theorem feedback (U B : ℝ)
    (lower : 2945627126629773/10^16 ≤ U) (upper : B < 29443745650499/10^14) :
    12525615798/10^14 < U-B := by
  norm_num at lower upper ⊢
  linarith

theorem small_feedback (U B : ℝ)
    (upper : U ≤ 104452757677648/10^15+(26701753/87243750)*( (1/10)/(594/3125) )^17)
    (lower : 104479405434908/10^15 ≤ B) :
    U-B < -21/10^6 := by
  apply lt_of_le_of_lt (sub_le_sub upper lower)
  norm_num

#print axioms small_feedback
#print axioms decompose
#print axioms disjoint_sides
#print axioms axial
#print axioms green_finite
#print axioms rad_finite
#print axioms short_mono
#print axioms short_certificate
#print axioms feedback
end
end Lens190
