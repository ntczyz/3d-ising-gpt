import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OctaTwist23
open scoped BigOperators

-- Fourier twists indexed by subsets of the cuts. Each new cut has majorant w.
def twistSum : List ℝ → ℝ
  | [] => 1
  | w :: ws => twistSum ws + w * twistSum ws

theorem twists_factor (ws : List ℝ) :
    twistSum ws = (ws.map (fun w => 1+w)).prod := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [twistSum, ih]; ring

-- Odd cut widths 1,3,...,2R-1 occur once on each side of the equator.
theorem odd_budget (R : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) :
    (∑ j ∈ Finset.range R, Real.log (1+x^(2*j+1))) ≤ x/(1-x^2) := by
  have hg : (∑ j ∈ Finset.range R, x^(2*j+1)) * (1-x^2) =
      x - x^(2*R+1) := by
    induction R with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      have he : 2*(n+1)+1 = (2*n+1)+2 := by omega
      rw [he, pow_add]
      ring
  calc
    _ ≤ ∑ j ∈ Finset.range R, x^(2*j+1) := by
      apply Finset.sum_le_sum
      intro j _
      have ht := Real.log_le_sub_one_of_pos (show 0 < 1+x^(2*j+1) by positivity)
      linarith
    _ ≤ _ := by
      apply (le_div_iff (show 0 < 1-x^2 by nlinarith [mul_pos (sub_pos.mpr hx') (show 0<1+x by linarith)])).2
      rw [hg]
      linarith [pow_nonneg hx (2*R+1)]

theorem row_pressure (V full row entropy err C : ℝ) (hV : 0 < V)
    (h : V*(full-row)=entropy-err) (lo : 0≤err) (hi : err≤C) :
    row+entropy/V-C/V ≤ full ∧ full ≤ row+entropy/V := by
  constructor <;> field_simp [hV.ne']
  · apply (div_le_iff hV).2
    nlinarith
  · apply (le_div_iff hV).2
    nlinarith

end OctaTwist23


