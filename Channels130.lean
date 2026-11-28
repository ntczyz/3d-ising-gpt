import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Channels130

-- Given survival of the endpoints, the two copies share one terminal parity.
theorem covariance (p a b c d : ℝ) :
    p*a*c+(1-p)*b*d-(p*a+(1-p)*b)*(p*c+(1-p)*d)=p*(1-p)*(a-b)*(c-d) := by ring

theorem strict_rank_one (p a b c d : ℝ) (hp : 0<p) (h1 : p<1) (h : b<a) (k : d<c) :
    0<p*a*c+(1-p)*b*d-(p*a+(1-p)*b)*(p*c+(1-p)*d) := by
  rw [covariance]
  exact mul_pos (mul_pos (mul_pos hp (sub_pos.mpr h1)) (sub_pos.mpr h)) (sub_pos.mpr k)

-- Conditional path collision comparison after clearing positive denominators.
theorem collision_compare (t z : ℝ) :
    (1+z)*(1-t)^2-(1-z)*(1+t)^2=2*(z*(1+t^2)-2*t) := by ring

theorem path_gap (s : ℝ) (hs : 0<s) (h1 : s<1) (k : Nat) :
    (1+s)^(k+2) < 2^(k+1)*(1+s^(k+2)) := by
  induction k with
  | zero => norm_num; nlinarith only [sq_pos_of_pos (sub_pos.mpr h1)]
  | succ k ih =>
    have hpow : s^(k+2)<1 := pow_lt_one (le_of_lt hs) h1 (by omega)
    have hgap := mul_pos (sub_pos.mpr h1) (sub_pos.mpr hpow)
    calc
      _ = (1+s)^(k+2)*(1+s) := pow_succ _ _
      _ < (2^(k+1)*(1+s^(k+2)))*(1+s) := mul_lt_mul_of_pos_right ih (by linarith)
      _ ≤ _ := by
        change 2^(k+1)*(1+s^(k+2))*(1+s) ≤ 2^((k+1)+1)*(1+s^((k+2)+1))
        rw [pow_succ (2:ℝ) (k+1),pow_succ s (k+2)]
        linarith only [mul_nonneg (show 0≤(2:ℝ)^(k+1) by positivity) hgap.le]
end Channels130

