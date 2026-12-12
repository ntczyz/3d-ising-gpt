import Fold164GrayFree
import Corner160Box
open Fold160 Finset Classical
open scoped BigOperators
noncomputable section
namespace Fold164.Gray
variable {n : ℕ}

abbrev Load := ℝ × ℝ
def side (n : ℕ) := (2:ℝ)^n
def load (l : List (Fin n)) : Option (Fin n) → Load
  | none => (↑(∑ i : Fin n,size (after l (edge i))),↑(size (field l)))
  | some h => (↑(∑ i : Fin n,if i=h then 0 else size (projected h (after l (edge i)))),
      ↑(size (projected h (field l))))

theorem first_axis (h : Fin n) : load [] (some h) = (side n - 2,0) := by
  have e : projected h (field []) = fun _ => False := by funext _; simp [projected,field]
  simp only [load,e]
  apply Prod.ext
  · have z := all_projection [] h
    simp [stop] at z
    simp only [Prod.fst]
    rw [eq_sub_iff_add_eq,side]
    exact_mod_cast z
  · simp [size]

theorem fresh (n : ℕ) : load ([] : List (Fin n)) none = (side n - 1,0) := by
  have e : @field n [] = fun _ => False := rfl
  simp only [load,e]
  apply Prod.ext
  · have z := all_edges ([] : List (Fin n))
    simp [stop] at z
    simp only [Prod.fst]
    rw [eq_sub_iff_add_eq,side]
    exact_mod_cast z
  · simp [size]

theorem filled (l : List (Fin n)) (e : l ≠ []) (h : Option (Fin n)) :
    (load l h).1 + (load l h).2 = side n := by
  cases h with
  | none =>
    simp only [load,field_mass l e,side]
    exact_mod_cast all_edges l
  | some h =>
    simp only [load,projected_field l e,side]
    exact_mod_cast all_projection l h

theorem full_low (l : List (Fin (n+1))) (h : Option (Fin (n+1)))
    (e : Fin.last n ∈ l) : load l h=(0,side (n+1)) := by
  have w : l ≠ [] := by intro a; simp [a] at e
  have u := filled l w h
  have p : stop l=n+1 := by
    have z := stop_le l
    have q : ¬stop l ≤ (Fin.last n).val := fun r =>
      lt_irrefl _ ((stop_iff l _).mpr r _ e)
    simp at q
    omega
  have eq : (load l h).2=side (n+1) := by
    cases h with
    | none =>
      simp only [load,field_mass l w,p,side]
      simp
    | some h =>
      simp only [load,projected_field l w,p,if_neg (not_le.mpr h.isLt),side]
      simp
  exact Prod.ext (by simp [eq] at u;exact u) eq

theorem limits (l : List (Fin n)) (h : Option (Fin n)) :
    0 ≤ (load l h).1 ∧ 0 ≤ (load l h).2 ∧ (load l h).2 ≤ side n := by
  have a : 0 ≤ (load l h).1 ∧ 0 ≤ (load l h).2 := by
    cases h <;> simp only [load] <;> constructor <;> positivity
  refine ⟨a.1,a.2,?_⟩
  by_cases e : l=[]
  · subst l
    cases h <;> simp [fresh,first_axis,side]
  linarith [a.1,filled l e h]

#print axioms filled
#print axioms full_low
end Fold164.Gray
