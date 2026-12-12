import Flip159Move
import Corner158Block
open Tile148 (spin V)
open Finset Mirror150 Flip158 Bridge155 Bridge158 Corner158
open scoped Matrix BigOperators
noncomputable section
namespace Flip159
variable {n : ℕ}

def step (p q : L n → ℝ) (g : L n → L n) : Sq (L n) :=
  fun z w => (if z=w then p w else 0)+(if z=g w then q w else 0)

theorem step_apply (p q : L n → ℝ) (g : L n → L n) (x w : L n) :
    (basis n*step p q g) x w=p w*bell w x+q w*bell (g w) x := by
  simp [step,basis,Matrix.mul_apply,mul_add,sum_add_distrib,mul_comm]

def anchor (t : ℝ) (c : U) (n : ℕ) : Sq (L (n+1)) :=
  step (fun w => stay t (A c*parity w) (r (w 0)))
    (fun w => hop t (A c*parity w) (r (w 0))*s c)
    (fun w => Fin.cons (right (w 0)) (Fin.tail w))

def inner (t : ℝ) (n : ℕ) (i : Fin (n+1)) : Sq (L (n+2)) :=
  step (fun w => stay t (s (w i.castSucc)) (r (w i.succ)))
    (fun w => hop t (s (w i.castSucc)) (r (w i.succ))) (move n i)

def gate (t : ℝ) (c : U) : (n : ℕ) → Fin n → Sq (L n)
  | 0 => Fin.elim0
  | 1 => fun _ => anchor t c 0
  | n+2 => Fin.cases (anchor t c (n+1)) (inner t n)

theorem gate_zero (t : ℝ) (c : U) (n : ℕ) :
    gate t c (n+1) 0=anchor t c n := by cases n <;> simp [gate]

theorem gate_succ (t : ℝ) (c : U) (i : Fin (n+1)) :
    gate t c (n+2) i.succ=inner t n i := by simp [gate]

theorem start (t : ℝ) (c : U) (x w : L (n+1)) :
    V t c (x 0)*bell w x=(basis (n+1)*anchor t c n) x w := by
  rw [anchor,step_apply]
  simpa only [Fin.cons_self_tail] using center t c (w 0) (x 0) (Fin.tail w) (Fin.tail x)

def link (t : ℝ) (c : U) (i : Fin n) (x : L n) := V t (before c x i) (x i)

theorem gate_matrix (t : ℝ) (c : U) (i : Fin n) :
    Matrix.diagonal (link t c i)*basis n=basis n*gate t c n i := by
  ext x w
  rw [Matrix.diagonal_mul,link]
  change V t _ _ *bell w x=_
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [before_zero,gate_zero,start]
    cases n with
    | zero => exact Fin.elim0 j
    | succ n =>
      rw [before_succ,gate_succ,inner,step_apply]
      exact bond t j w x

theorem gate_rep (t : ℝ) (c : U) (i : Fin n) :
    rep (Matrix.diagonal (link t c i)) = gate t c n i := by
  rw [rep,mul_assoc,gate_matrix,←mul_assoc,back,Bridge158.inverse,one_mul]

#print axioms gate_matrix
#print axioms gate_rep
end Flip159
