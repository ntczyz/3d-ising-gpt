import Bridge155Peel
import Bridge155Weighted
import Bridge155Flip
open scoped Matrix BigOperators
open Finset Mirror150
noncomputable section
namespace Bridge155
variable {X : Type*} [Fintype X] [DecidableEq X] {n m : ℕ}
variable (D : X → ℝ) (V : X → X → ℝ)

theorem turn_weight (u : Line X m) (v : Line X (n+1)) (h : Line X (m+1) → ℝ) :
    weighted D V u v h = ∑ a : Line (Line X (n+1)) m, grid D V v u a *
      h (Fin.cons (v (Fin.last n)) (swapGrid a (Fin.last n))) := by
  rw [weighted]
  apply Fintype.sum_equiv (swapEquiv X m (n+1))
  intro a
  change grid D V u v a * _ = grid D V v u (swapGrid a) * _
  rw [grid_swap]
  rfl

theorem weighted_left (u : Line X (m+1)) (v : Line X (n+1)) (h : Line X (m+2) → ℝ) :
    weighted D V u v h = ∑ b : Line X (n+1), row D V v (u 0) b *
      weighted D V (Fin.tail u) b (fun y => h (Fin.cons (v (Fin.last n)) y)) := by
  rw [turn_weight,line_sum]
  apply sum_congr rfl
  intro b _
  rw [turn_weight,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [grid_cons,mul_assoc]
  have e : swapGrid (Fin.cons b p) (Fin.last n) =
      (Fin.cons (b (Fin.last n)) (swapGrid p (Fin.last n)) : Line X (m+1)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [swapGrid]
  rw [e]

theorem corner_weight (u v : Line X (n+2)) (h : Line X (n+3) → ℝ) :
    weighted D V u v h =
    ∑ x,∑ a : Line X (n+1), ∑ b : Line X (n+1),
      row D V u (v 0) (Fin.cons x a) * row D V (Fin.tail v) x b *
        weighted D V a b (fun z => h (Fin.cons (v (Fin.last (n+1))) z)) := by
  rw [weighted_succ,line_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro a _
  rw [weighted_left,Fin.cons_zero,Fin.tail_cons,mul_sum]
  apply sum_congr rfl
  intro b _
  rw [mul_assoc]
  rfl

theorem row_corner (u : Line X (n+1)) (x z : X) (a : Line X n) :
    row D V u z (Fin.cons x a) =
      D x * V (u 0) x * V z x * (beam V (Fin.tail u) a * side D V x a) := by
  rw [row,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,before_zero,before_cons,
    beam,side,Fin.tail,prod_mul_distrib]
  ring

theorem row_side (u a : Line X n) (x : X) :
    row D V u x a = beam V u a * side D V x a := by
  simp only [row,beam,side,prod_mul_distrib]
  ring

theorem tri_cons (s : X) (a : Line X (n+2)) (x : X) (d : Line X (n+1))
    (h : Line X (n+3) → ℝ) :
    tri D V s (n+2) a (Fin.cons x d) h =
      V (a 0) x * ∑ y, row D V (Fin.tail a) x y *
      tri D V x (n+1) y d (fun u => h (Fin.cons (a (Fin.last (n+1))) u)) := by
  have e := tri_column D V s (a 0) x (Fin.tail a) d h
  rw [Fin.cons_self_tail,lastOf_succ] at e
  simp only [row_side]
  exact e

#print axioms weighted_left
#print axioms corner_weight
#print axioms tri_cons
end Bridge155
