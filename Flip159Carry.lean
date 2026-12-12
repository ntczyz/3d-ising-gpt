import Flip159Bit
import Corner159Charge
open Tile148 (spin V)
open Finset Mirror150 Flip158 Bridge155 Bridge158 Corner158 Corner159
open scoped Matrix BigOperators
noncomputable section
namespace Flip159
variable {n : ℕ}

theorem charges_sq (w : L n) (i : Fin n) : (charges n w i)^2=1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [charges,Fin.cons_zero,mul_pow,parity_sq,Pauli149.spin_sq,one_mul]
    rw [charges,Fin.cons_succ]
    exact ih _ _

theorem head_charge (c : U) (w : L (n+1)) :
    charges (n+1) w 0= -productBit c (n+1) 0 w*A c := by
  rw [←Fin.cons_self_tail w,charge_cons,Fin.cons_zero,bit_zero,parity_cons,Fin.cons_zero]
  let d := w 0
  let z := Fin.tail w
  change parity z *s d= -(A c*(phase d *parity z)*r d)*A c
  have p : A c^2=1 := by rw [A_sr,mul_pow,s_sq,r_sq,one_mul]
  rw [phase,A_sr d]
  linear_combination -(r d^2*s d*parity z)*p - s d * parity z * r_sq d

theorem next_zero (w : L (n+2)) :
    charges (n+2) w (Fin.succ 0)= -(s (w 0)*r (w (Fin.succ 0)))*charges (n+2) w 0 := by
  let d := w 0
  let e := w (Fin.succ 0)
  let z := Fin.tail (Fin.tail w)
  have m : Fin.tail w=Fin.cons e z := (Fin.cons_self_tail _).symm
  rw [charges,Fin.cons_succ,Fin.cons_zero,m,charge_cons,Fin.cons_zero,parity_cons]
  change parity z*s e= -(s d*r e)*(phase e*parity z*s d)
  rw [phase,A_sr e]
  linear_combination -(r e^2*s e*parity z)*s_sq d - s e*parity z*r_sq e

theorem next_charge (i : Fin (n+1)) (w : L (n+2)) :
    charges (n+2) w i.succ= -(s (w i.castSucc)*r (w i.succ))*charges (n+2) w i.castSucc := by
  induction n with
  | zero =>
    rw [show i=0 by apply Fin.ext;simp]
    exact next_zero w
  | succ n ih =>
    refine Fin.cases (next_zero w) (fun j => ?_) i
    rw [show j.succ.castSucc=j.castSucc.succ from rfl,charges,Fin.cons_succ,Fin.cons_succ]
    exact ih j (Fin.tail w)

theorem carry (c : U) (w : L n) (i : Fin n) :
    charges n w i= -productBit c n i w * before (A c) (charges n w) i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [before_zero,head_charge]
    cases n with
    | zero => exact Fin.elim0 j
    | succ n =>
      rw [before_succ,bit_succ]
      exact next_charge j w

theorem from_left (c : U) (w : L n) :
    propagate n (A c) (fun i => productBit c n i w)=charges n w :=
  propagate_rule (carry c w)

theorem strings_left (t : ℝ) (c : U) (w : L n) :
    strings t n w=∏ i,(1+t*propagate n (A c) (fun j => productBit c n j w) i) := by
  rw [from_left]
  rfl
#print axioms carry
#print axioms from_left
#print axioms strings_left
end Flip159
