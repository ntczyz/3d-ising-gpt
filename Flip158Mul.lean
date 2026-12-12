import Flip158
open Finset Tile148 Pauli149 Mirror150 Bridge155 Corner155 Corner156
open scoped Matrix BigOperators
noncomputable section
namespace Flip158
variable {n : ℕ}
theorem Q_symm (b : ℝ) (n : ℕ) : (Q b n)ᵀ=Q b n := by
  induction n generalizing b with
  | zero => ext; rfl
  | succ n ih =>
    ext u v
    rw [Matrix.transpose_apply,←Fin.cons_self_tail u,←Fin.cons_self_tail v,Q_cons,Q_cons]
    have eq : rev (Fin.cons (v 0) (Fin.tail v))=Fin.cons (u 0) (Fin.tail u) ↔
        rev (Fin.cons (u 0) (Fin.tail u))=Fin.cons (v 0) (Fin.tail v) := by
      rw [Fin.cons_self_tail,Fin.cons_self_tail]
      constructor
      · intro h
        rw [←h,rev_rev]
      · intro h
        rw [←h,rev_rev]
    rw [if_congr eq rfl rfl]
    congr 1
    · by_cases e : rev (Fin.cons (u 0) (Fin.tail u))=Fin.cons (v 0) (Fin.tail v)
      · have k := congrFun e 0
        simp only [Fin.cons_self_tail,rev] at k
        rw [←k,A_bar]
      simp only [if_neg e,mul_zero]
    by_cases e : v 0=u 0
    · rw [e,if_pos rfl,if_pos rfl]
      exact congrArg (fun M : Sq (L n) => M (Fin.tail u) (Fin.tail v)) (ih _)
    rw [if_neg e,if_neg (Ne.symm e)]

theorem S_left (M : Sq (L n)) (x y : L n) :
    (S n * M) x y=M (rev x) y := by
  simp [S,Matrix.mul_apply]

theorem S_right (M : Sq (L n)) (x y : L n) :
    (M*S n) x y=M x (rev y) := by
  have e (z : L n) : rev z=y ↔ rev y=z := by
    constructor
    · intro h
      rw [←h,rev_rev]
    intro h
    rw [←h,rev_rev]
  simp [S,Matrix.mul_apply,e]

theorem Q_left (b : ℝ) (M : Sq (L (n+1))) (a : U) (x : L n) (v : L (n+1)) :
    (Q b (n+1)*M) (Fin.cons a x) v =
      (b-A a)*M (Fin.cons (bar a) (rev x)) v +
      ∑ y : L n,Q (A a) n x y * M (Fin.cons a y) v := by
  rw [Matrix.mul_apply]
  have e (y : L (n+1)) : Q b (n+1) (Fin.cons a x) y =
      (b-A a)*(if Fin.cons (bar a) (rev x)=y then 1 else 0)+
      (if a=y 0 then Q (A a) n x (Fin.tail y) else 0) := by
    simp only [Q,rev_cons,Fin.cons_zero,Fin.tail_cons]
  simp only [e,add_mul,sum_add_distrib]
  congr 1
  · simp [mul_assoc]
  rw [line_sum]
  simp only [Fin.cons_zero,Fin.tail_cons,ite_mul,zero_mul,sum_ite_irrel,sum_const_zero]
  simp

theorem Q_right (b : ℝ) (M : Sq (L (n+1))) (d : U) (y : L n) (u : L (n+1)) :
    (M*Q b (n+1)) u (Fin.cons d y) =
      (b-A d)*M u (Fin.cons (bar d) (rev y)) +
      ∑ x : L n,M u (Fin.cons d x) * Q (A d) n x y := by
  have e := Q_left b Mᵀ d y u
  rw [←Matrix.transpose_apply (M*Q b (n+1)),Matrix.transpose_mul,Q_symm]
  refine Eq.trans e ?_
  congr 1
  apply sum_congr rfl
  intro x _
  rw [mul_comm]
  exact congrArg (fun K : Sq (L n) => M u (Fin.cons d x)*K x y) (Q_symm (A d) n)

theorem rev_comm {M : Sq (L n)} (h : ∀ b,Q b n * M=M * Q b n) :
    S n*M=M*S n := by
  have p : (Q 1 n-Q 0 n)*M=M*(Q 1 n-Q 0 n) := by
    rw [sub_mul,mul_sub,h,h]
  simpa only [Q_sub,sub_zero,one_smul] using p

theorem rev_entry {M : Sq (L n)} (h : S n*M=M*S n) (x y : L n) :
    M (rev x) y=M x (rev y) := by rw [←S_left M x y,h,S_right]

#print axioms Q_symm
#print axioms Q_left
#print axioms Q_right
end Flip158
