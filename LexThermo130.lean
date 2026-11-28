import IntegerWall130
import LexStable130
import LexOrder130
import Mathlib.Analysis.Complex.Basic

namespace LexThermo130
open scoped BigOperators
open LimitWall130 Filter JetDisk130 RectGas130
noncomputable section
structure Box where
  x : Nat
  y : Nat
  z : Nat
  edge : Bond
def row (v : Box) (j : Nat) : ℤ :=
  PowerSeries.coeff ℤ j (IntegerWall130.defect (grid v.x v.y v.z) (sites v.x v.y v.z) v.edge)

theorem budget (v : Box) : Budget (fun j => (row v j:ℝ)) radius (2/25) := by
  intro n
  cases n with
  | zero => simp; norm_num
  | succ d =>
    have h := true_coefficients d v.x v.y v.z (sites v.x v.y v.z) v.edge
    simpa only [N,WallNorm130.size,IntegerWall130.coefficient_integer,row,Real.norm_eq_abs] using h

theorem lower (boxes : Nat → Box) (k : Nat) : ∃ b : ℤ,∀ l,b≤row (boxes l) k := by
  let b : ℤ := ⌊(-(2/25)/radius^k : ℝ)⌋
  have hb : (b:ℝ)≤ -(2/25)/radius^k := Int.floor_le _
  refine ⟨b,fun l => ?_⟩
  have s := budget (boxes l) (k+1)
  have term : ‖(row (boxes l) k:ℝ)‖*radius^k≤2/25 :=
    (Finset.single_le_sum (fun j _ => mul_nonneg (norm_nonneg (row (boxes l) j:ℝ)) (pow_nonneg (by norm_num : 0≤radius) j))
       (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans s
  have pos : 0<radius^k := pow_pos (by norm_num) _
  have ab := (le_div_iff pos).2 term
  rw [Real.norm_eq_abs] at ab
  have lo := (abs_le.mp ab).1
  rw [neg_div] at hb
  exact_mod_cast hb.trans lo

def ordered (boxes : Nat → Box) := ∀ l (x : ℝ),0<x → x<radius →
  (∑' j : Nat,(row (boxes (l+1)) j:ℝ)*x^j)≤∑' j : Nat,(row (boxes l) j:ℝ)*x^j

theorem stabilizes (boxes : Nat → Box) (h : ordered boxes) :
    ∃ a : Nat → ℤ,Stable (fun l => row (boxes l)) a := by
  apply LexStable130.stable_of_lex _ (lower boxes)
  intro l k prev
  have ord := LexOrder130.ordered (show 0<radius by norm_num) (show 0≤(2/25:ℝ) by norm_num)
    _ _ (budget (boxes (l+1))) (budget (boxes l)) (h l) k (fun j hj => congrArg (Int.cast (R:=ℝ)) (prev j hj))
  exact_mod_cast ord

theorem complex_budget (v : Box) : Budget (fun k => (row v k:ℂ)) radius (2/25) := by
  intro n
  simpa only [←Complex.ofReal_intCast,Complex.norm_real] using budget v n

theorem complex_branch (boxes : Nat → Box) (h : ordered boxes) :
    ∃ a : Nat → ℤ, Stable (fun l => row (boxes l)) a ∧
      Budget (fun k => (a k:ℂ)) radius (2/25) ∧
      ∀ z : ℂ, ‖z‖<radius →
        Tendsto (fun l => ∑' k : Nat,(row (boxes l) k:ℂ)*z^k) atTop
          (nhds (∑' k : Nat,(a k:ℂ)*z^k)) := by
  obtain ⟨a,hst⟩ := stabilizes boxes h
  have hs := LexStable130.stable_map hst (Int.cast (R:=ℂ))
  exact ⟨a,hst,budget_limit hs (fun l => complex_budget (boxes l)),
    fun z hz => limit_value (by norm_num : 0<radius) hs (fun l => complex_budget (boxes l)) z hz⟩
end
end LexThermo130
