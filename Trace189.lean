import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Two feedback orders on the odd transfer band. No commutativity
of the operators is used. The trace sees a cyclic average. -/
namespace Trace189
variable {A R : Type*} [Ring A] [CommRing R]
def oneMark (a b : A) : ℕ → A
  | 0 => 0
  | n+1 => oneMark a b n * a + a^n * b
def twoMarks (a b c : A) : ℕ → A
  | 0 => 0
  | n+1 => twoMarks a b c n * a + oneMark a b n * b + a^n * c

theorem append (a b : A) (i j : ℕ) :
    oneMark a b (i+j)=oneMark a b i * a^j + a^i * oneMark a b j := by
  induction j with
  | zero => simp [oneMark]
  | succ j ih =>
    rw [Nat.add_succ,oneMark,ih,pow_add,pow_succ,oneMark]
    simp only [add_mul,mul_add,mul_assoc]
    abel

theorem left (a b : A) (j : ℕ) :
    oneMark a b (j+1) = a * oneMark a b j + b * a^j := by
  rw [Nat.add_comm,append,add_comm]
  simp [oneMark]

variable (tr : A →+ R) (cycle : ∀ x y, tr (x*y)=tr (y*x))

theorem rotate (a b : A) (n j : ℕ) :
    tr (a^n*b*a^j)=tr (b*a^(j+n)) := by
  rw [mul_assoc,cycle (a^n),mul_assoc,pow_add]

theorem first_aux (a b : A) (n j : ℕ) :
    tr (oneMark a b (n+1)*a^j) = ((n: R)+1)*tr (b*a^(j+n)) := by
  induction n generalizing j with
  | zero => simp [oneMark]
  | succ n ih =>
    rw [oneMark,add_mul,map_add,mul_assoc,← pow_succ',ih,
      rotate tr cycle,show j+1+n=j+(n+1) by omega,Nat.cast_succ]
    ring

theorem first (a b : A) (n : ℕ) :
    tr (oneMark a b (n+1))=((n:R)+1)*tr (b*a^n) := by
  simpa using first_aux tr cycle a b n 0

theorem split_pair (a b : A) (m j : ℕ) :
    tr (oneMark a b m*b*a^j) + tr (a^m*b*oneMark a b j) =
      tr (b*oneMark a b (j+m)) := by
  rw [append,mul_add,map_add,add_comm,
      mul_assoc (a^m),cycle (a^m),mul_assoc,
      mul_assoc (oneMark a b m),cycle (oneMark a b m),mul_assoc]

theorem second_aux (a b c : A) (n j : ℕ) :
    2*tr (twoMarks a b c (n+1)*a^j)+tr (oneMark a b (n+1)*oneMark a b j)
      = ((n:R)+1)*(2*tr (c*a^(j+n))+tr (b*oneMark a b (j+n))) := by
  induction n generalizing j with
  | zero => simp [twoMarks,oneMark]
  | succ n ih =>
    have ih' := ih (j+1)
    have m := split_pair tr cycle a b (n+1) j
    rw [left a b j,mul_add,map_add,← mul_assoc,← mul_assoc,
        show j+1+n=j+(n+1) by omega] at ih'
    rw [oneMark,twoMarks,add_mul,add_mul,
        map_add,map_add,add_mul,map_add,rotate tr cycle,Nat.cast_succ]
    calc
      _ = 2*tr (twoMarks a b c (n+1)*a^(j+1))+
          (tr (oneMark a b (n+1)*a*oneMark a b j)+tr (oneMark a b (n+1)*b*a^j))+
          (2*tr (c*a^(j+(n+1)))+
          (tr (oneMark a b (n+1)*b*a^j)+tr (a^(n+1)*b*oneMark a b j))) := by
            rw [pow_succ' a j,← mul_assoc]
            ring
      _ = _ := by rw [ih',m]; ring

theorem second (a b c : A) (n : ℕ) :
    2*tr (twoMarks a b c (n+1)) =
       ((n:R)+1)*(2*tr (c*a^n)+tr (b*oneMark a b n)) := by
  simpa [oneMark] using second_aux tr cycle a b c n 0

section
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem pass (P : Matrix X Y R) (Q : Matrix Y X R) (k : ℕ) :
    (P*Q)^k * P = P * (Q*P)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Matrix.mul_assoc,ih,pow_succ']
    simp only [Matrix.mul_assoc]

theorem reduce (P : Matrix X Y R) (Q : Matrix Y X R)
    (F : Matrix X X R) (k : ℕ) :
    Matrix.trace ((P*Q)^(k+1)*F) = Matrix.trace ((Q*P)^k*(Q*F*P)) := by
  rw [pow_succ,←Matrix.mul_assoc,pass,Matrix.mul_assoc,Matrix.mul_assoc,
      Matrix.trace_mul_comm P]
  simp only [Matrix.mul_assoc]

end
#print axioms append
#print axioms first
#print axioms second
#print axioms reduce
end Trace189
