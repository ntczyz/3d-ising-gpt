import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Surface19

-- Integer intervals [-N,N); central cuts are between -1 and 0.
def cross (x y : ℤ) : Prop := (x<0 ∧ 0≤y) ∨ (y<0 ∧ 0≤x)
theorem shifted_cut (n x y s : ℤ) (hx : -n≤x ∧ x<n) (hy : -n≤y ∧ y<n)
    (hs : s = -n ∨ s=0 ∨ s=n) :
    cross (x+s) (y+s) → cross x y := by
  unfold cross
  omega
theorem locations (n x : ℤ) (hx : -n≤x ∧ x<n) :
    -2*n≤x ∧ x<2*n ∧
    (x<0 → -2*n≤x-n ∧ x-n < -n) ∧
    (0≤x → n≤x+n ∧ x+n<2*n) := by omega
theorem four_intervals (n z : ℤ) (hz : -2*n≤z ∧ z<2*n) :
    (-n≤z ∧ z<n) ∨ (-n≤z+n ∧ z+n<0 ∧ z < -n) ∨
       (0≤z-n ∧ z-n<n ∧ n≤z) := by omega
def earlier (x y a b : ℤ) := y<b ∨ (y=b ∧ x<a)
theorem same_past (x y a b i j : ℤ) :
    earlier (x+i) (y+j) (a+i) (b+j) ↔ earlier x y a b := by
  unfold earlier
  omega

-- Finite dyadic iteration, with interval [lo,hi] covering every seam increment.
theorem telescope (e h : ℕ → ℝ) (lo hi : ℝ)
    (step : ∀ j, 2*e j = h j + e (j+1))
    (band : ∀ j, lo ≤ h j ∧ h j ≤ hi)
    (j k : ℕ) :
    (2:ℝ)^k*e j ≥ ((2:ℝ)^k-1)*lo + e (j+k) ∧
    (2:ℝ)^k*e j ≤ ((2:ℝ)^k-1)*hi + e (j+k) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    obtain ⟨l,u⟩ := ih (j+1)
    have hs := step j
    have hb := band j
    have hpow : 0≤(2:ℝ)^k := by positivity
    rw [pow_succ]
    have add : j + (k+1) = (j+1)+k := by omega
    rw [add]
    constructor
    · nlinarith [mul_nonneg hpow (sub_nonneg.mpr hb.1), congrArg (fun x : ℝ => 2^k*x) hs]
    · nlinarith [mul_nonneg hpow (sub_nonneg.mpr hb.2), congrArg (fun x : ℝ => 2^k*x) hs]
theorem extrapolate (n p small big h e cap : ℝ) (hn : 0<n)
    (edge : h=2*n*(big-small)) (tail : e=n*(p-small)) (band : h≤e ∧ e≤cap) :
    0≤p-(2*big-small) ∧ p-(2*big-small)≤(cap-h)/n := by
  constructor
  · by_contra hh
    have hh2 := mul_neg_of_pos_of_neg hn (lt_of_not_ge hh)
    nlinarith [band.1]
  · apply (le_div_iff hn).2
    nlinarith [band.2]
end Surface19
