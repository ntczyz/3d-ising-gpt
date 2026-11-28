import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PolygonGas4
-- Each list item is one candidate polygon. blocked state and pairwise
-- compatibility are Boolean because this proof is finite and constructive.
def gas {α : Type*} (z : α → ℝ) (ok : α → α → Bool) :
    List α → (α → Bool) → ℝ
  | [], _ => 1
  | x::xs, a => gas z ok xs a + if a x then
      z x*gas z ok xs (fun y => a y && ok x y) else 0

theorem nonneg {α : Type*} (z : α → ℝ) (hz : ∀ x, 0≤z x)
    (ok : α → α → Bool) (xs : List α) (a : α → Bool) : 0≤gas z ok xs a := by
  induction xs generalizing a with
  | nil => simp [gas]
  | cons x xs ih =>
    simp only [gas]
    apply add_nonneg (ih _)
    split
    · exact mul_nonneg (hz x) (ih _)
    · rfl

theorem mono {α : Type*} (z : α → ℝ) (hz : ∀ x, 0≤z x)
    (ok : α → α → Bool) (xs : List α) (a b : α → Bool)
    (h : ∀ i, a i=true → b i=true) : gas z ok xs a ≤ gas z ok xs b := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    simp only [gas]
    apply add_le_add (ih a b h)
    by_cases ha : a x=true
    · simp only [ha,h x ha,if_true]
      apply mul_le_mul_of_nonneg_left _ (hz x)
      apply ih
      intro i hh
      have hh' : a i=true ∧ ok x i=true := by simpa using hh
      obtain ⟨h₁,h₂⟩ := hh'
      simp [h i h₁,h₂]
    · simp only [ha,if_false]
      split
      · exact mul_nonneg (hz x) (nonneg z hz ok xs _)
      · rfl

theorem delete_one {α : Type*} (z : α → ℝ) (hz : ∀ x, 0≤z x)
    (ok : α → α → Bool) (xs : List α) (x : α) (a : α → Bool) :
    gas z ok (x::xs) a ≤ (1+z x)*gas z ok xs a := by
  have hh := mono z hz ok xs (fun i => a i && ok x i) a
    (fun i h => (show a i=true ∧ ok x i=true by simpa using h).1)
  simp only [gas]
  split
  · nlinarith [mul_le_mul_of_nonneg_left hh (hz x)]
  · nlinarith [mul_nonneg (hz x) (nonneg z hz ok xs a)]

theorem delete_many {α : Type*} (z : α → ℝ) (hz : ∀ x, 0≤z x)
    (ok : α → α → Bool) (drop keep : List α) (a : α → Bool) :
    gas z ok (drop++keep) a ≤ (drop.map (fun x => 1+z x)).prod * gas z ok keep a := by
  induction drop with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append,List.map_cons,List.prod_cons,mul_assoc]
    exact (delete_one z hz ok (xs++keep) x a).trans
      (mul_le_mul_of_nonneg_left ih (by linarith [hz x]))

theorem increment (z Z Zavoid C : ℝ) (hz : 0≤z) (hp : 0<C)
    (h : Z≤C*Zavoid) : (1+z/C)*Z ≤ Z+z*Zavoid := by
  have hh := mul_le_mul_of_nonneg_left h hz
  rw [← div_self hp.ne',← add_div, div_mul_eq_mul_div]
  apply (div_le_iff hp).mpr
  nlinarith
end PolygonGas4
