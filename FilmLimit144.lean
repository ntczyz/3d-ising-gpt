import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FilmLimit144
open Filter

/-- A bound on all column increments beyond n bounds the ordinary pressure
limit P_k/k, including the fixed intercept from the first n columns. -/
theorem column_limit (P : ℕ → ℝ) (n : ℕ) (lo hi p : ℝ)
    (h : ∀ j, n≤j → lo≤P (j+1)-P j ∧ P (j+1)-P j≤hi)
    (lim : Tendsto (fun k : ℕ => P k / (k:ℝ)) atTop (nhds p)) :
    lo≤p ∧ p≤hi := by
  have cuts (k : ℕ) (hk : n≤k) :
      (k:ℝ)*lo+(P n-(n:ℝ)*lo)≤P k ∧ P k≤(k:ℝ)*hi+(P n-(n:ℝ)*hi) := by
    induction k, hk using Nat.le_induction with
    | base => constructor <;> linarith
    | succ k hk ih =>
      simp only [Nat.cast_succ,add_mul,one_mul]
      exact ⟨by linarith [(h k hk).1,ih.1],by linarith [(h k hk).2,ih.2]⟩
  have quotient (a : ℝ) (k : ℕ) (hk : 0<(k:ℝ)) :
      ((k:ℝ)*a+(P n-(n:ℝ)*a))/k=a+(P n-(n:ℝ)*a)/k := by
    rw [add_div,mul_div_cancel_left₀ _ (ne_of_gt hk)]
  have side (a : ℝ) :
      Tendsto (fun k : ℕ => a+(P n-(n:ℝ)*a)/k) atTop (nhds a) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x:=a)).add (tendsto_const_div_atTop_nhds_zero_nat (P n-(n:ℝ)*a))
  constructor
  · apply le_of_tendsto_of_tendsto (side lo) lim
    filter_upwards [eventually_ge_atTop (max n 1)] with k hk
    have pos : 0<(k:ℝ) := Nat.cast_pos.mpr (by omega)
    rw [←quotient lo k pos]
    exact div_le_div_of_nonneg_right (cuts k (by omega)).1 pos.le
  · apply le_of_tendsto_of_tendsto lim (side hi)
    filter_upwards [eventually_ge_atTop (max n 1)] with k hk
    have pos : 0<(k:ℝ) := Nat.cast_pos.mpr (by omega)
    rw [←quotient hi k pos]
    exact div_le_div_of_nonneg_right (cuts k (by omega)).2 pos.le

/-- A geometric bound on each mixed two-cut gain implies the surface-free
bulk estimate. The thermodynamic limit is assumed only for P_k/k. -/
theorem bulk_bracket (P d : ℕ → ℝ) (q b p : ℝ)
    (hq : 0≤q) (hb : 0≤b) (hd : ∀ j, d j=P (j+1)-P j)
    (gain : ∀ j, 0≤d (j+1)-d j ∧ d (j+1)-d j≤b*(1-q)*q^j)
    (lim : Tendsto (fun k : ℕ => P k/(k:ℝ)) atTop (nhds p)) (n : ℕ) :
    d n≤p ∧ p≤d n+b*q^n := by
  apply column_limit P n _ _ _ _ lim
  intro k hk
  rw [←hd]
  have along : d n ≤ d k ∧ d k+b*q^k ≤ d n+b*q^n := by
    induction k, hk using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ k hk ih =>
      rw [pow_succ]
      exact ⟨by linarith [ih.1,(gain k).1],by nlinarith [ih.2,(gain k).2]⟩
  exact ⟨along.1,by linarith [along.2,mul_nonneg hb (pow_nonneg hq k)]⟩

#print axioms column_limit
#print axioms bulk_bracket
end FilmLimit144
