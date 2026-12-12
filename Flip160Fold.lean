import Flip160Charge
import Bridge158Eigen
open Tile148 (spin)
open Flip158 Finset
open scoped BigOperators Matrix
noncomputable section
namespace Flip160
variable {n : ℕ}

def bits : {n : ℕ} → L n → List (Bool × Bool)
  | 0,_ => []
  | _+1,w => (w 0 false,w 0 true)::bits (Fin.tail w)

def global : List (Bool × Bool) → ℝ
  | [] => 1
  | (_,p)::l => spin p*global l

def ket : {n : ℕ} → L n → L n → ℝ
  | 0,_,_ => 1
  | _+1,w,x => B (w 0 false) (w 0 true) (x 0)*ket (Fin.tail w) (Fin.tail x)

theorem ket_cons (d a : U) (w x : L n) :
    ket (Fin.cons d w) (Fin.cons a x)=B (d false) (d true) a*ket w x :=
  by simp [ket]

theorem bits_cons (d : U) (w : L n) :
    bits (Fin.cons d w)=(d false,d true)::bits w := by simp [bits]

theorem ket_rev (w x : L n) : ket w (rev x)=global (bits w)*ket w x := by
  induction n with
  | zero => simp [ket,bits,global]
  | succ n ih =>
    rw [←Fin.cons_self_tail w,←Fin.cons_self_tail x,rev_cons,ket_cons,ket_cons,
      bits_cons,global,flip_sign,ih]
    ring

theorem linear_charge (l : List (Bool × Bool)) (b c : ℝ) :
    chargeFrom b l-chargeFrom c l=(b-c)*global l := by
  induction l generalizing b c with
  | nil => simp [chargeFrom,global]
  | cons d l ih =>
    obtain ⟨a,p⟩ := d
    rw [chargeFrom,chargeFrom,ih,global,append,append]
    ring

theorem site_value (b : ℝ) (d a : U) (w : L n) (h : B (d false) (d true) a≠0) :
    (b-A a)*global (bits (Fin.cons d w))+chargeFrom (A a) (bits w)=
      chargeFrom b (bits (Fin.cons d w)) := by
  have q : tag a=d false := by
    by_contra p
    exact h (if_neg p)
  have e : A a=spin (d false) := by rw [←q,tag_sign]
  rw [bits_cons,global,chargeFrom,e]
  have s := linear_charge (bits w) (append b (d false) (d true)) (spin (d false))
  rw [append] at *
  linear_combination -s

theorem Q_ket (b : ℝ) (w x : L n) :
    (Q b n *ᵥ ket w) x=chargeFrom b (bits w)*ket w x := by
  induction n generalizing b with
  | zero => simp [Matrix.mulVec,Matrix.dotProduct,Q_zero,ket,bits,chargeFrom]
  | succ n ih =>
    rw [←Fin.cons_self_tail w,←Fin.cons_self_tail x]
    generalize w 0=d
    generalize x 0=a
    generalize Fin.tail w=z
    generalize Fin.tail x=u
    rw [Bridge158.Q_action,ket_rev,ket_cons]
    simp only [ket_cons,mul_left_comm (Q (A a) n u _ ) (B (d false) (d true) a),←mul_sum]
    have e : ∑ y,Q (A a) n u y * ket z y = chargeFrom (A a) (bits z) * ket z u :=
      ih (A a) z u
    rw [e]
    by_cases h : B (d false) (d true) a=0
    · simp [h]
    linear_combination B (d false) (d true) a * ket z u * site_value b d a z h

#print axioms ket_rev
#print axioms Q_ket
end Flip160
