import Flip159
open Tile148 (spin V)
open Flip158 Bridge155 Bridge158
open scoped Matrix BigOperators
noncomputable section
namespace Flip159
variable {n : ℕ}

theorem V_gate (t u v : ℝ) (a b : U) (h : A a*A b= -(u*v)) :
    V t a b=stay t u v+hop t u v*(s a*s b) := by
  rw [V_expand,h,stay,hop]
  ring

theorem center_sign (c a d : U) (w : L n) (h : atom (parity w) d a≠0) :
    A c*A a= -(A c*parity (Fin.cons d w)*r d) := by
  rw [atom_support _ _ _ h,parity_cons,phase,A_sr d]
  linear_combination -(A c * s d * parity w) * r_sq d

theorem pair_sign (a b d e : U) (w : L n)
    (h : atom (parity (Fin.cons e w)) d a≠0) (k : atom (parity w) e b≠0) :
    A a*A b= -(s d*r e) := by
  rw [atom_support _ _ _ h,atom_support _ _ _ k,parity_cons,phase,A_sr e]
  linear_combination -(s d*r e*parity w^2)*s_sq e - (s d*r e)*parity_sq w

theorem center_flip (d a : U) (w x : L n) :
    bell (Fin.cons (right d) w) (Fin.cons a x)=s a*bell (Fin.cons d w) (Fin.cons a x) := by
  rw [bell_cons,bell_cons,atom_right,mul_assoc]

theorem pair_flip (d e a b : U) (w x : L n) :
    bell (Fin.cons (left d) (Fin.cons (right e) w)) (Fin.cons a (Fin.cons b x))=
      s a*s b*bell (Fin.cons d (Fin.cons e w)) (Fin.cons a (Fin.cons b x)) := by
  rw [bell_cons,parity_cons,phase_right,neg_mul,atom_left,center_flip,bell_cons d a,parity_cons]
  ring

theorem center (t : ℝ) (c d a : U) (w x : L n) :
    V t c a*bell (Fin.cons d w) (Fin.cons a x)=
      stay t (A c*parity (Fin.cons d w)) (r d)*bell (Fin.cons d w) (Fin.cons a x)+
      hop t (A c*parity (Fin.cons d w)) (r d)*s c*bell (Fin.cons (right d) w) (Fin.cons a x) := by
  rw [center_flip]
  by_cases h : atom (parity w) d a=0
  · simp only [bell_cons,h,zero_mul,mul_zero,add_zero]
  rw [V_gate _ _ _ _ _ (center_sign c a d w h)]
  ring

theorem adjacent (t : ℝ) (d e a b : U) (w x : L n) :
    V t a b*bell (Fin.cons d (Fin.cons e w)) (Fin.cons a (Fin.cons b x))=
      stay t (s d) (r e)*bell (Fin.cons d (Fin.cons e w)) (Fin.cons a (Fin.cons b x))+
      hop t (s d) (r e)*bell (Fin.cons (left d) (Fin.cons (right e) w))
        (Fin.cons a (Fin.cons b x)) := by
  rw [pair_flip]
  by_cases h : atom (parity (Fin.cons e w)) d a=0
  · simp only [bell_cons,h,zero_mul,mul_zero,add_zero]
  by_cases k : atom (parity w) e b=0
  · simp only [bell_cons,k,zero_mul,mul_zero,add_zero]
  rw [V_gate _ _ _ _ _ (pair_sign a b d e w h k)]
  ring

theorem pair_parity (d e : U) (w : L n) :
    parity (Fin.cons (left d) (Fin.cons (right e) w)) =
      parity (Fin.cons d (Fin.cons e w)) := by
  simp only [parity_cons,phase_left,phase_right]
  ring

#print axioms center
#print axioms adjacent
#print axioms pair_parity
end Flip159
