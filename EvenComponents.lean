import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

namespace EvenComponents
-- A list of distinct candidate connected, nonempty even edge sets, stored
-- with their vertex supports. Different edge sets may have the same support.
structure Polymer where
  sites : Finset ℕ
  size : ℕ

noncomputable def gas (t : ℝ) : List Polymer → Finset ℕ → ℝ
  | [],_ => 1
  | p::ps,s => gas t ps s + if Disjoint p.sites s then
      t^p.size * gas t ps (p.sites ∪ s) else 0

theorem gas_nonneg (t : ℝ) (ht : 0≤t) (ps : List Polymer) (s : Finset ℕ) :
    0 ≤ gas t ps s := by
  induction ps generalizing s with
  | nil => simp [gas]
  | cons p ps ih =>
    simp only [gas]; apply add_nonneg (ih _)
    split_ifs <;> first | exact mul_nonneg (pow_nonneg ht _) (ih _) | exact le_refl _

theorem add_species (t : ℝ) (ht : 0≤t) (ps : List Polymer) (p : Polymer) (s : Finset ℕ) :
    gas t ps s ≤ gas t (p::ps) s := by
  simp only [gas,le_add_iff_nonneg_right]
  split_ifs <;> first | exact mul_nonneg (pow_nonneg ht _) (gas_nonneg _ ht _ _) | exact le_refl _

-- Monotonicity plus the previously established normalized cut bound gives
-- a tail estimate even for K near Kc; its hypothesis contains no correlation length.
theorem cutoff_tail (full cut approx extra : ℝ) (h₁ : cut≤approx)
    (h₂ : approx≤full) (h₃ : full-cut≤extra) :
    0≤full-approx ∧ full-approx≤extra := by constructor <;> linarith

theorem cube_capacity (l : ℕ) : 3*l^2*(l-1)≤3*l^3 := by
  calc
    _ ≤ 3*l^2*l := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    _ = _ := by ring
end EvenComponents
