import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace WidthRenewal121
open Finset BigOperators

-- Truncated renewal weights are rescaled to sum to one at the lower root.
theorem hit_le_one (p R : ℕ → ℝ) (n : ℕ) (hp : ∀ j,0≤p j)
    (total : ∑ j∈range n,p (j+1)=1) (base : R 0=1)
    (rec : ∀ k, k<n → R (k+1)=∑ j∈range (k+1),p (j+1)*R (k-j)) :
    ∀ k, k≤n → R k≤1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => simp [base]
    | succ k =>
      rw [rec k (by omega)]
      calc
        _ ≤ ∑ j∈range (k+1),p (j+1) := by
          apply sum_le_sum; intro j _
          simpa using mul_le_mul_of_nonneg_left (ih (k-j) (by omega) (by omega)) (hp (j+1))
        _ ≤ ∑ j∈range n,p (j+1) := sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun i _ _ => hp _)
        _ = 1 := total

-- If all moments R_j≤B^j, summing their dyadic majorant at 2B cannot reach one.
theorem dyadic (n : ℕ) : (∑ k∈range n,(1/2:ℝ)^(k+1)) = 1-(1/2:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

theorem two_bonds (w x y xy : ℝ) (p : (1+w*x)*(1+w*y) ≠ 0) :
    (1+w*x+w*y+w^2*xy)/((1+w*x)*(1+w*y)) =
      1+w^2*(xy-x*y)/((1+w*x)*(1+w*y)) := by
  field_simp
  ring

theorem odds_lower (w x y xy c : ℝ) (hw : 0≤w) (hx : x≤1) (hy : y≤1)
    (px : 0<1+w*x) (py : 0<1+w*y) (hc : 0≤c) (cov : c≤xy-x*y) :
    1+w^2*c/(1+w)^2 ≤ (1+w*x+w*y+w^2*xy)/((1+w*x)*(1+w*y)) := by
  rw [two_bonds _ _ _ _ (mul_pos px py).ne']
  apply add_le_add_left
  apply div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg w) hc) (mul_pos px py)
    (show (1+w*x)*(1+w*y) ≤ (1+w)^2 by
      rw [pow_two]; apply mul_le_mul <;> nlinarith only [hw,px.le,py.le,
        mul_nonneg hw (sub_nonneg.mpr hx),mul_nonneg hw (sub_nonneg.mpr hy)]) |>.trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cov (sq_nonneg w)) (mul_pos px py).le

theorem log_sandwich (ell lower slab B area gap k : ℝ) (hk : 0<k)
    (slablo : slab≤k*lower) (slabhi : (k+1)*ell≤slab+area*B)
    (overlap : k*ell-slab≥gap) (rootcap : k*lower≤slab+k*Real.log 2) :
    gap/k-Real.log 2 ≤ ell-lower ∧ (k+1)*(ell-lower) ≤ area*B-lower := by
  constructor
  · have : gap≤k*(ell-lower+Real.log 2) := by linarith
    have := (div_le_iff hk).2 (by simpa [mul_comm] using this)
    linarith
  · linarith

end WidthRenewal121

