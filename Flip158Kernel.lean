import Flip158Mul
open Finset Tile148 Pauli149 Mirror150 Bridge155 Corner155 Corner156
open scoped Matrix BigOperators
noncomputable section
namespace Flip158
variable {n : ℕ}
theorem V_bar (t : ℝ) (a d : U) : V t (bar a) (bar d)=V t a d :=
  (Flip155.vertical_same t (fun _ => true) a d).symm

theorem D_bar (t : ℝ) (a : U) : plane t F (bar a)=plane t F a := by
  unfold plane
  simp only [F,prod_singleton]
  change 1+t*(A (bar a))=1+t*(A a)
  rw [A_bar]

/-- A cut between opposite row products has cancelling bond energies. -/
theorem cancel (t : ℝ) (a d : U) :
    (A a-A d)*V t a (bar d)=(A a-A d)*V t a d := by
  cases h : a false <;> cases k : a true <;>
    cases l : d false <;> cases m : d true <;>
    simp [A,bar,V,edge,Fintype.prod_bool,spin,h,k,l,m] <;> first | (left; ring) | ring

theorem kernel_cons (t : ℝ) (a d : U) (x y : L n) :
    kernel (V (I:=Bool) t) (n+1) (Fin.cons a x) (Fin.cons d y)=V t a d*kernel (V (I:=Bool) t) n x y := by
  rw [kernel,Fin.prod_univ_succ]
  simp [kernel]

theorem shift (a d : U) (M : Sq (L n)) (x y : L n) :
    (M*Q (A a) n) x y-(M*Q (A d) n) x y=(A a-A d)*M x (rev y) := by
  change (M*Q (A a) n-M*Q (A d) n) x y=_
  rw [←mul_sub,Q_sub,Matrix.mul_smul,Matrix.smul_apply,S_right,smul_eq_mul]

theorem kernel_comm (t b : ℝ) (n : ℕ) :
    Q b n * kernel (V (I:=Bool) t) n = kernel (V (I:=Bool) t) n * Q b n := by
  induction n generalizing b with
  | zero =>
    ext u v
    simp [Matrix.mul_apply,Q,kernel]
  | succ n ih =>
    have e (a d : U) (x y : L n) :
        (Q b (n+1)*kernel (V (I:=Bool) t) (n+1)) (Fin.cons a x) (Fin.cons d y)=
        (kernel (V (I:=Bool) t) (n+1)*Q b (n+1)) (Fin.cons a x) (Fin.cons d y) := by
      rw [Q_left,Q_right]
      have l : V t (bar a) d=V t a (bar d) := by rw [←V_bar t (bar a) d,bar_bar]
      let M : Sq (L n) := kernel (V (I:=Bool) t) n
      have m : kernel (V (I:=Bool) t) n (rev x) y=kernel (V (I:=Bool) t) n x (rev y) :=
        rev_entry (rev_comm ih) _ _
      have left : (∑ z : L n,Q (A a) n x z * (V t a d * M z y)) =
          V t a d*(Q (A a) n*M) x y := by
        rw [Matrix.mul_apply,mul_sum]
        apply sum_congr rfl
        intro z _
        ring
      have right : (∑ z : L n,V t a d*M x z*Q (A d) n z y) =
          V t a d*(M*Q (A d) n) x y := by
        simp only [Matrix.mul_apply,mul_assoc,mul_sum]
      simp only [kernel_cons,l,m]
      dsimp only [M] at left right
      rw [left,right,ih]
      linear_combination
        V t a d * shift a d (kernel (V (I:=Bool) t) n) x y -
        kernel (V (I:=Bool) t) n x (rev y)*cancel t a d
    ext u v
    simpa only [Fin.cons_self_tail] using e (u 0) (v 0) (Fin.tail u) (Fin.tail v)

#print axioms cancel
#print axioms kernel_comm
end Flip158
