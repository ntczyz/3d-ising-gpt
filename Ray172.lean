import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Finset Classical
open scoped BigOperators
noncomputable section
namespace Ray172
variable {I : Type*} [Fintype I] {T : I → I → ℝ} {f : I → ℝ} {l : ℝ}

def term (T : I → I → ℝ) (f g : I → ℝ) (i j : I) :=
  T i j * f i * f j * (g i / f i - g j / f j)^2

theorem identity (hs : ∀ i j,T i j = T j i) (hf : ∀ i,0 < f i)
    (he : ∀ i,∑ j,T i j * f j = l * f i) (g : I → ℝ) :
    l * (∑ i,g i^2) - (∑ i,∑ j,T i j * g i * g j) =
      (1/2:ℝ) * ∑ i,∑ j,T i j * f i * f j * (g i / f i - g j / f j)^2 := by
  let D (i j : I) := T i j * f j * (g i ^ 2 / f i)
  have a : (∑ i,∑ j,D i j) = l * ∑ i,g i^2 := by
    rw [mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    dsimp only [D]
    rw [←sum_mul,he]
    field_simp [(hf i).ne']
    ring
  have b : (∑ i,∑ j,D j i) = l * ∑ i,g i^2 := by rw [sum_comm,a]
  have p (i j : I) : T i j * f i * f j * (g i / f i - g j / f j)^2 =
      D i j + D j i - 2 * (T i j * g i * g j) := by
    dsimp only [D]
    rw [hs j i]
    field_simp [(hf i).ne',(hf j).ne']
    ring
  simp only [p,sum_sub_distrib,sum_add_distrib,←mul_sum,a,b]
  ring

theorem term_nonneg (hp : ∀ i j,0 < T i j) (hf : ∀ i,0 < f i) (g : I → ℝ) (i j : I) :
    0 ≤ term T f g i j :=
  mul_nonneg (mul_pos (mul_pos (hp i j) (hf i)) (hf j)).le (sq_nonneg _)

theorem nonneg (hs : ∀ i j,T i j = T j i) (hp : ∀ i j,0 < T i j) (hf : ∀ i,0 < f i)
    (he : ∀ i,∑ j,T i j * f j = l * f i) (g : I → ℝ) :
    0 ≤ l * (∑ i,g i^2) - (∑ i,∑ j,T i j * g i * g j) := by
  rw [identity hs hf he g]
  exact mul_nonneg (half_pos zero_lt_one).le (sum_nonneg (fun i _ =>
    sum_nonneg (fun j _ => term_nonneg hp hf g i j)))

theorem eq_zero_iff (hs : ∀ i j,T i j = T j i) (hp : ∀ i j,0 < T i j) (hf : ∀ i,0 < f i)
    (he : ∀ i,∑ j,T i j * f j = l * f i) (g : I → ℝ) :
    l * (∑ i,g i^2) - (∑ i,∑ j,T i j * g i * g j) = 0 ↔ ∃ c : ℝ,∀ i,g i = c * f i := by
  rw [identity hs hf he g]
  change (1/2:ℝ) * (∑ i,∑ j,term T f g i j) = 0 ↔ _
  rw [mul_eq_zero,or_iff_right (show (1/2:ℝ) ≠ 0 by norm_num)]
  constructor
  · intro h
    have z (i j : I) : term T f g i j = 0 := by
      have u := (sum_eq_zero_iff_of_nonneg (fun k _ =>
        sum_nonneg (fun t _ => term_nonneg hp hf g k t))).mp h i (mem_univ _)
      exact (sum_eq_zero_iff_of_nonneg (fun t _ => term_nonneg hp hf g i t)).mp u j (mem_univ _)
    rcases isEmpty_or_nonempty I with e | hI
    · exact ⟨0,fun i => isEmptyElim i⟩
    let j := Classical.choice hI
    refine ⟨g j / f j,fun i => ?_⟩
    have w := z i j
    rw [term,mul_eq_zero,or_iff_right (mul_pos (mul_pos (hp i j) (hf i)) (hf j)).ne',
        sq_eq_zero_iff,sub_eq_zero] at w
    exact (div_eq_iff (hf i).ne').mp w
  · rintro ⟨c,u⟩
    have v (i : I) : g i / f i = c := (div_eq_iff (hf i).ne').mpr (u i)
    simp [term,v]

#print axioms identity
#print axioms nonneg
#print axioms eq_zero_iff
end Ray172
