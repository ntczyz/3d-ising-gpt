import Flip158Kernel
open Finset Tile148 Pauli149 Mirror150 Bridge155 Corner155 Corner156
open scoped Matrix BigOperators
noncomputable section
namespace Flip158
variable {n : ℕ}
abbrev W (t : ℝ) (a : U) (x : L n) := wire (plane t F) (V t) a x
theorem W_cons (t : ℝ) (a c : U) (x : L n) :
    W t c (Fin.cons a x)=plane t F a*V t c a*W t a x :=
  Flip155.wire_cons _ _ _ _ _

theorem W_rev (t : ℝ) (c : U) (x : L n) :
    W t (bar c) (rev x)=W t c x := by
  induction n generalizing c with
  | zero => simp [W,wire]
  | succ n ih =>
    rw [←Fin.cons_self_tail x,rev_cons,W_cons,W_cons,D_bar,V_bar,ih]

theorem W_head (t : ℝ) (c a : U) (x : L n) :
    (A c-A a)*W t c (rev (Fin.cons a x))=(A c-A a)*W t c (Fin.cons a x) := by
  rw [rev_cons,W_cons,W_cons,D_bar,W_rev]
  linear_combination plane t F a * W t a x * cancel t c a

theorem W_entry (t : ℝ) (c : U) (u v : L n) :
    Q (A c) n u v*W t c v=W t c u*Q (A c) n u v := by
  induction n generalizing c with
  | zero => simp [W,wire]
  | succ n ih =>
    have p (a d : U) (x y : L n) :
        Q (A c) (n+1) (Fin.cons a x) (Fin.cons d y)*W t c (Fin.cons d y)=
          W t c (Fin.cons a x)*Q (A c) (n+1) (Fin.cons a x) (Fin.cons d y) := by
      rw [Q_cons,add_mul,mul_add]
      congr 1
      · by_cases h : rev (Fin.cons a x)=Fin.cons d y
        · rw [if_pos h,mul_one,←h,W_head,mul_comm]
        simp only [if_neg h,mul_zero,zero_mul]
      by_cases h : a=d
      · subst d
        rw [if_pos rfl,W_cons,W_cons]
        linear_combination plane t F a * V t c a * ih a x y
      simp only [if_neg h,zero_mul,mul_zero]
    simpa only [Fin.cons_self_tail] using p (u 0) (v 0) (Fin.tail u) (Fin.tail v)

theorem wire_comm (t : ℝ) (c : U) (n : ℕ) :
    Q (A c) n*Matrix.diagonal (weight t F c n) =
      Matrix.diagonal (weight t F c n)*Q (A c) n := by
  ext x y
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  exact W_entry t c x y
#print axioms W_rev
#print axioms W_entry
#print axioms wire_comm
end Flip158
