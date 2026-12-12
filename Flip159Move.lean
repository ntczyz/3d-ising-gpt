import Flip159Head
open Tile148 (spin V)
open Flip158 Bridge155 Bridge158
open scoped Matrix BigOperators
noncomputable section
namespace Flip159
variable {n : ℕ}

def first (w : L (n+2)) : L (n+2) :=
  Fin.cons (left (w 0)) (Fin.cons (right (w 1)) (Fin.tail (Fin.tail w)))

def move : (n : ℕ) → Fin (n+1) → L (n+2) → L (n+2)
  | 0,_,w => first w
  | n+1,i,w => Fin.cases (first w)
      (fun j => Fin.cons (w 0) (move n j (Fin.tail w))) i

theorem move_zero (d e : U) (w : L n) :
    move n 0 (Fin.cons d (Fin.cons e w))=Fin.cons (left d) (Fin.cons (right e) w) := by
  have h : (1 : Fin (n+2))=Fin.succ (0 : Fin (n+1)) := rfl
  have a (x : L (n+2)) : move n 0 x=first x := by
    cases n <;> simp [move]
  rw [a,first,h]
  simp

theorem move_succ (i : Fin (n+1)) (d : U) (w : L (n+2)) :
    move (n+1) i.succ (Fin.cons d w)=Fin.cons d (move n i w) := by simp [move]

theorem move_parity (i : Fin (n+1)) (w : L (n+2)) :
    parity (move n i w)=parity w := by
  have zero (k : ℕ) (x : L (k+2)) : parity (move k 0 x)=parity x := by
    generalize e : Fin.tail x=y
    have t := pair_parity (x 0) (y 0) (Fin.tail y)
    rw [←move_zero,Fin.cons_self_tail,←e,Fin.cons_self_tail] at t
    exact t
  induction n with
  | zero =>
    rw [show i=0 by apply Fin.ext;simp]
    exact zero 0 w
  | succ n ih =>
    refine Fin.cases (zero _ w) (fun j => ?_) i
    rw [←Fin.cons_self_tail w,move_succ,parity_cons,parity_cons,ih]

theorem bond_zero (t : ℝ) (w x : L (n+2)) :
    V t (x 0) (x (Fin.succ 0))*bell w x =
      stay t (s (w 0)) (r (w (Fin.succ 0)))*bell w x+
      hop t (s (w 0)) (r (w (Fin.succ 0)))*bell (move n 0 w) x := by
  have a (d e u v : U) (w x : L n) :
      V t u v*bell (Fin.cons d (Fin.cons e w)) (Fin.cons u (Fin.cons v x)) =
        stay t (s d) (r e)*bell (Fin.cons d (Fin.cons e w)) (Fin.cons u (Fin.cons v x))+
        hop t (s d) (r e)*bell (move n 0 (Fin.cons d (Fin.cons e w))) (Fin.cons u (Fin.cons v x)) := by
    rw [move_zero,adjacent]
  simpa only [Fin.cons_self_tail] using a (w 0) ((Fin.tail w) 0)
    (x 0) ((Fin.tail x) 0) (Fin.tail (Fin.tail w)) (Fin.tail (Fin.tail x))

theorem bond (t : ℝ) (i : Fin (n+1)) (w x : L (n+2)) :
    V t (x i.castSucc) (x i.succ)*bell w x =
      stay t (s (w i.castSucc)) (r (w i.succ))*bell w x+
      hop t (s (w i.castSucc)) (r (w i.succ))*bell (move n i w) x := by
  induction n with
  | zero =>
    rw [show i=0 by apply Fin.ext;simp]
    exact bond_zero t w x
  | succ n ih =>
    refine Fin.cases (bond_zero t w x) (fun j => ?_) i
    rw [←Fin.cons_self_tail w,←Fin.cons_self_tail x,move_succ]
    simp only [show j.succ.castSucc=j.castSucc.succ from rfl,Fin.cons_succ,bell_cons,move_parity]
    linear_combination atom (parity (Fin.tail w)) (w 0) (x 0)*ih j (Fin.tail w) (Fin.tail x)

#print axioms move_parity
#print axioms bond
end Flip159
