import Corner156Cross
open Finset Tile148 Pauli149 Mirror150 Bridge155 Corner155 Corner156
open scoped Matrix BigOperators
noncomputable section
namespace Flip158
abbrev U := Tile148.Config Bool
abbrev L (n : ℕ) := Bridge155.Line U n
def F : Finset (Bool × Bool) := {(false,true)}
def A (a : U) := spin (a false)*spin (a true)
def bar (a : U) : U := fun i => !(a i)
variable {n : ℕ}
def rev (x : L n) : L n := fun i => bar (x i)
def S (n : ℕ) : Sq (L n) := fun x y => if rev x=y then 1 else 0

def Q (b : ℝ) : (n : ℕ) → Sq (L n)
  | 0 => fun _ _ => b
  | n+1 => fun x y => (b-A (x 0))*(if rev x=y then 1 else 0)+
      (if x 0=y 0 then Q (A (x 0)) n (Fin.tail x) (Fin.tail y) else 0)

theorem Q_zero (b : ℝ) (x y : L 0) : Q b 0 x y=b := rfl

theorem Q_cons (b : ℝ) (a d : U) (x y : L n) :
    Q b (n+1) (Fin.cons a x) (Fin.cons d y)=
      (b-A a)*(if rev (Fin.cons a x)=Fin.cons d y then 1 else 0)+
      (if a=d then Q (A a) n x y else 0) := by simp [Q]

theorem bar_bar (a : U) : bar (bar a)=a := by funext i;simp [bar]
theorem rev_rev (x : L n) : rev (rev x)=x := by funext i;exact bar_bar _
theorem rev_cons (a : U) (x : L n) :
    rev (Fin.cons a x)=Fin.cons (bar a) (rev x) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [rev]

theorem A_bar (a : U) : A (bar a)=A a := by
  cases h : a false <;> cases j : a true <;> norm_num [A,bar,spin,h,j]

theorem Q_sub (b c : ℝ) (n : ℕ) : Q b n - Q c n=(b-c) • S n := by
  ext x y
  cases n with
  | zero =>
    have e : rev x=y := funext (fun i => Fin.elim0 i)
    simp [Q,S,e]
  | succ n =>
    simp only [Q,Matrix.sub_apply,S,Matrix.smul_apply,smul_eq_mul]
    ring

#print axioms Q_cons
#print axioms Q_sub
end Flip158
