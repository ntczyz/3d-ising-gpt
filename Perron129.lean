import Obstruction40
namespace Perron129
open Obstruction40

theorem monotone (p : P) (x y : ℝ) (hx : 0≤x) (hxy : x≤y) (hp : ∀ c∈p,0≤c) :
    val x p ≤ val y p := by
  induction p with
  | nil => simp [val]
  | cons k p ih =>
    have tail : ∀ c∈p,0≤c := fun c hc => hp c (by simp [hc])
    exact add_le_add_left (mul_le_mul hxy (ih tail) (val_nonneg p x hx tail) (hx.trans hxy)) _

-- A polynomial in u with one coefficient sign change can be represented after
-- dividing by a power of u as low(1/u) - u*high(u).
theorem changes_once (low high : P) (x y : ℝ) (hx : 0<x) (hxy : x<y)
    (hn : ∀ c∈low,0≤c) (hn' : ∀ c∈high,0≤c) (nz : ∃ c∈high,0<c) :
    val (1/y) low - y*val y high < val (1/x) low - x*val x high := by
  have hy := hx.trans hxy
  have a := monotone low (1/y) (1/x) (by positivity) (one_div_le_one_div_of_le hx hxy.le) hn
  have b := monotone high x y hx.le hxy.le hn'
  have c := val_pos high x hx hn' nz
  have h : x*val x high < y*val y high :=
    (mul_lt_mul_of_pos_right hxy c).trans_le (mul_le_mul_of_nonneg_left b hy.le)
  linarith

theorem exclusion_window (x y t T d : ℝ) (ht : 0<t) (hT : 0<T) (hx : T<x) (hy : t<y)
    (bound : d<(T*t)^4) : (x*y)^4 ≠ d := by
  have a : T*t < x*y := (mul_lt_mul_of_pos_right hx ht).trans (mul_lt_mul_of_pos_left hy (hT.trans hx))
  have : d < (x*y)^4 := bound.trans_le (pow_le_pow_left (mul_nonneg hT.le ht.le) a.le 4)
  exact ne_of_gt this
end Perron129
