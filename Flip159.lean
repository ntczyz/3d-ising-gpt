import Bridge158
open Tile148 (spin V edge)
open Pauli149 (spin_sq)
open Flip158 Bridge155
open Bridge158
open scoped Matrix BigOperators
noncomputable section
namespace Flip159
variable {n : ℕ}
def s (d : U) := spin (d false)
def r (d : U) := spin (d true)
def left (d : U) : U := fun i => if i then d i else !(d i)
def right (d : U) : U := fun i => if i then !(d i) else d i

def stay (t u v : ℝ) := (1-t^2*u*v)/4
def hop (t u v : ℝ) := t*(1-u*v)/4

theorem s_sq (a : U) : s a^2=1 := spin_sq _
theorem r_sq (a : U) : r a^2=1 := spin_sq _
theorem s_left (d : U) : s (left d)= -s d := by
  cases h : d false <;> simp [s,left,h,spin]
theorem r_right (d : U) : r (right d)= -r d := by
  cases h : d true <;> simp [r,right,h,spin]
theorem s_right (d : U) : s (right d)=s d := rfl
theorem r_left (d : U) : r (left d)=r d := rfl
theorem A_sr (a : U) : A a=s a*r a := rfl
theorem phase_left (d : U) : phase (left d)= -phase d := by
  rw [phase,phase,A_sr,A_sr,s_left,r_left]
  ring
theorem phase_right (d : U) : phase (right d)= -phase d := by
  rw [phase,phase,A_sr,A_sr,r_right,s_right]
  ring

theorem atom_right (t : ℝ) (d a : U) : atom t (right d) a=s a*atom t d a := by
  unfold atom
  rw [phase_right,show right d false=d false from rfl]
  split <;> cases h : a false <;> simp [s,h,spin]
theorem atom_left (t : ℝ) (d a : U) : atom (-t) (left d) a=s a*atom t d a := by
  unfold atom
  rw [phase_left,show spin (left d false)= -spin (d false) from s_left d,neg_mul_neg]
  split <;> cases h : a false <;> simp [s,h,spin]

theorem atom_support (t : ℝ) (d a : U) (h : atom t d a≠0) : A a=t*s d := by
  by_contra p
  exact h (if_neg p)

theorem same (t u : ℝ) (h : u^2=1) : stay t u u=(1-t^2)/4 ∧ hop t u u=0 := by
  simp only [stay,hop,mul_assoc,←sq,h,sub_self,mul_zero,mul_one,zero_div,and_self]
theorem opposite (t u : ℝ) (h : u^2=1) :
    stay t u (-u)=(1+t^2)/4 ∧ hop t u (-u)=t/2 := by
  simp only [stay,hop,mul_assoc,mul_neg,←sq,h]
  constructor <;> ring

theorem free_fermion (t : ℝ) :
    ((1+t^2)/4)^2-(t/2)^2=((1-t^2)/4)^2 := by ring

theorem V_expand (t : ℝ) (x y : U) :
    V t x y = (1+t^2*(A x*A y))/4 + (t*(1+A x*A y)/4)*(s x*s y) := by
  simp only [V,Matrix.of_apply,Fintype.prod_bool,edge,A_sr]
  change ((1+t*r x*r y)/2)*((1+t*s x*s y)/2)=_
  linear_combination -(t*r x*r y*(s y)^2/4)*s_sq x - (t*r x*r y/4)*s_sq y

#print axioms atom_right
#print axioms atom_left
#print axioms V_expand
#print axioms free_fermion
end Flip159
