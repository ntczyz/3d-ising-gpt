import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace Identify129
open scoped BigOperators
variable {V : Type}
def matchWeight (s t : Bool) : ℤ := if s=t then 1 else -1
def parity (s : V → Bool) (pairs : List (V × V)) : ℤ :=
  (pairs.map (fun p => matchWeight (s p.1) (s p.2))).prod
def expand (s : V → Bool) : List (V × V) → ℤ
  | [] => 1
  | p::ps => 2*(if s p.1=s p.2 then expand s ps else 0) - expand s ps

theorem insertion (s : V → Bool) (ps : List (V × V)) : parity s ps = expand s ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [parity,List.map_cons,List.prod_cons] at ih ⊢
    rw [ih]
    cases h : decide (s p.1=s p.2) <;> simp at h <;> (simp [expand,matchWeight,h,ih]; try ring)

-- One constraint on the pinned spin's two possible assignments.
theorem identify_one (pin : Bool) (w : Bool → ℝ) :
    (if false=pin then w false else -w false) +
    (if true=pin then w true else -w true) =
    2*w pin - (w false+w true) := by cases pin <;> simp <;> ring

-- a/A is the estimated mass ratio, x/X the physical one.
theorem ratio_error (a A x X b : ℝ) (ha : 0≤a) (hA : 0<A) (hx : a≤x)
    (hX : A≤X) (hi : x≤X) (hu : x≤b*a) (hv : X≤b*A) (hb : 1≤b) :
    |a/A - x/X| ≤ b-1 := by
  have hX' : 0<X := by linarith

  have q : x/X≤1 := (div_le_one hX').2 hi
  have low : x/X ≤ b*(a/A) := by
    rw [← mul_div_assoc, div_le_div_iff hX' hA]
    exact le_trans (mul_le_mul_of_nonneg_right hu hA.le)
      (mul_le_mul_of_nonneg_left hX (mul_nonneg (by linarith) ha))
  have up : a/A ≤ b*(x/X) := by
    rw [← mul_div_assoc,div_le_div_iff hA hX']
    calc
      a*X ≤ a*(b*A) := mul_le_mul_of_nonneg_left hv ha
      _ = b*a*A := by ring
      _ ≤ b*x*A := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by linarith)) hA.le
  rw [abs_le]
  constructor
  · by_cases small : a/A≤1
    · linarith only [low,mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr small)]
    · linarith
  · linarith only [up,mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr q)]
end Identify129




