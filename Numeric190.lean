import Tail190

/-! Rational-arithmetic part of the two-family total. The path
coefficients are inputs, independently checked at small radii. -/
namespace Numeric190
open Return189
noncomputable section

def partialSum (t : ℝ) :=
    (-4)*t^5 +
    (108)*t^7 +
    (3700)*t^9 +
    (53012)*t^11 +
    (586788)*t^13 +
    (5819684)*t^15 +
    (54746580)*t^17 +
    (501389396)*t^19 +
    (4528860036)*t^21 +
    (40617452660)*t^23 +
    (362974474420)*t^25 +
    (3238055309316)*t^27 +
    (28864235080404)*t^29 +
    (257231666219764)*t^31 +
    (2292408488017636)*t^33 +
    (20432496149560260)*t^35 +
    (182155314322049092)*t^37 +
    (1624302234972181364)*t^39 +
    (14487774901793183732)*t^41 +
    (129254960509920685188)*t^43 +
    (1153458214603179330388)*t^45 +
    (10295863685029840775908)*t^47

def b : ℕ := 1360135024740956026161
def t : ℝ := 109/500
def base : ℝ := (8/3)*(b:ℝ)*t^49
def pos : ℝ := 6*25^2*base / (1-9*t^2*(26/25)^2)
def neg : ℝ := 97*base / (1-9*t^2*(101/97))

set_option maxRecDepth 3000 in
theorem B24 : row 24 25=b := by decide

set_option maxHeartbeats 1800000 in
theorem sums :
    10188626419142/10^15 < partialSum t ∧ partialSum t < 10188626419143/10^15 := by
  norm_num [partialSum,t]

theorem tails :
    pos < 97201/10^12 ∧ neg < 2436/10^12 := by
  norm_num [pos,neg,base,t,b]

theorem combine (S R : ℝ)
    (hs : 29443745650497/10^14 < S ∧ S < 29443745650499/10^14)
    (hr : -neg ≤ R ∧ R ≤ pos) :
    30462608048/10^11 < S+partialSum t+R ∧ S+partialSum t+R < 30462618013/10^11 := by
  have h := sums
  have u := tails
  norm_num at hs h u ⊢
  constructor <;> linarith

#print axioms B24
#print axioms sums
#print axioms tails
#print axioms combine
end
end Numeric190
