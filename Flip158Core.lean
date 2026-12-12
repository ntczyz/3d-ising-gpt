import Flip158Wire
open Finset Tile148 Pauli149 Mirror150 Bridge155 Corner155 Corner156
open scoped Matrix BigOperators
noncomputable section
namespace Flip158
variable {n : ℕ}

def slab (t : ℝ) (a : U) (C : Sq (L n)) : Sq (L n) :=
  plane t F a • (Matrix.diagonal (weight t F a n)*C*Matrix.diagonal (weight t F a n))

theorem slab_entry (t : ℝ) (a : U) (C : Sq (L n)) (x y : L n) :
    slab t a C x y=plane t F a * W t a x * W t a y * C x y := by
  rw [slab,Matrix.smul_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,smul_eq_mul]
  unfold weight W
  ring

theorem slab_comm (t : ℝ) (a : U) (C : Sq (L n)) (h : ∀ b,Q b n*C=C*Q b n) :
    Q (A a) n*slab t a C=slab t a C*Q (A a) n := by
  rw [slab,Matrix.mul_smul,Matrix.smul_mul,←mul_assoc,←mul_assoc,wire_comm,
    mul_assoc _ (Q _ _) C,h,←mul_assoc,mul_assoc _ (Q _ _),wire_comm,mul_assoc]
  simp only [mul_assoc]

theorem core_entry (t : ℝ) (C : Sq (L n)) (a d : U) (x y : L n) :
    core (plane t F) (V t) C (Fin.cons a x) (Fin.cons d y) =
    if a=d then slab t a C x y else 0 := by
  rw [Flip155.core_entry,slab_entry]
  by_cases p : a=d
  · subst d
    rfl
  simp only [if_neg p]

theorem head_swap (t b : ℝ) (C : Sq (L n)) (h : ∀ b,Q b n*C=C*Q b n)
    (a d : U) (x y : L n) :
    (b-A a)*core (plane t F) (V t) C (Fin.cons (bar a) (rev x)) (Fin.cons d y) =
      (b-A d)*core (plane t F) (V t) C (Fin.cons a x) (Fin.cons (bar d) (rev y)) := by
  rw [core_entry,core_entry]
  by_cases p : bar a=d
  · subst d
    have w : W t (bar a) y = W t a (rev y) := by rw [←W_rev t a,rev_rev]
    rw [bar_bar,if_pos rfl,if_pos rfl,A_bar,slab_entry,slab_entry,D_bar,W_rev,w,
      rev_entry (rev_comm h)]
  have q : a≠bar d := by
    intro e
    apply p
    rw [e,bar_bar]
  rw [if_neg p,if_neg q,mul_zero,mul_zero]

theorem core_comm (t b : ℝ) (C : Sq (L n)) (h : ∀ b,Q b n*C=C*Q b n) :
    Q b (n+1)*core (plane t F) (V t) C=core (plane t F) (V t) C*Q b (n+1) := by
  have e (a d : U) (x y : L n) :
      (Q b (n+1)*core (plane t F) (V t) C) (Fin.cons a x) (Fin.cons d y)=
      (core (plane t F) (V t) C*Q b (n+1)) (Fin.cons a x) (Fin.cons d y) := by
    rw [Q_left,Q_right,head_swap t b C h]
    congr 1
    simp only [core_entry]
    by_cases p : a=d
    · subst d
      simp only [if_pos rfl]
      exact congrArg (fun M : Sq (L n) => M x y) (slab_comm t a C h)
    simp only [if_neg p,mul_zero,zero_mul]
  ext u v
  simpa only [Fin.cons_self_tail] using e (u 0) (v 0) (Fin.tail u) (Fin.tail v)

theorem square_comm (t b : ℝ) (n : ℕ) :
    Q b n*square (plane t F) (V t) n=square (plane t F) (V t) n*Q b n := by
  induction n generalizing b with
  | zero =>
    ext u v
    simp [Matrix.mul_apply,square,rect_zero,Q]
  | succ n ih =>
    rw [grow_square,Flip155.kernel_sym,←mul_assoc,←mul_assoc,kernel_comm,
      mul_assoc _ (Q _ _),core_comm t b _ ih,←mul_assoc,mul_assoc _ (Q _ _),
      kernel_comm,mul_assoc]
    simp only [mul_assoc]

theorem dressed_comm (t : ℝ) (c : U) (n : ℕ) :
    Q (A c) n*dressed t F c n=dressed t F c n*Q (A c) n := by
  rw [as_product,←mul_assoc,wire_comm,mul_assoc,square_comm,mul_assoc]

#print axioms slab_comm
#print axioms core_comm
#print axioms square_comm
#print axioms dressed_comm
end Flip158
