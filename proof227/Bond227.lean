import Thermal198
import Pin223
import Pin220
set_option autoImplicit false
namespace Six227
open Ferro198 GraphSources105 Finset Real
noncomputable section
variable {V I : Type} [DecidableEq V] [Fintype V]

def site (i x : V) : ℕ := if x=i then 1 else 0
theorem unitChi (s : V→Bool) (i : V) : chi (site i) s=Field223.spin s i := by
  simp [site,chi,apply_ite,Field223.spin,Incident102.sign]

def law (a b : I→V) (E : Finset I) (K h : ℝ) :=
  insertAll (base univ site h) E (fun e=>ends (a e) (b e)) (tanh K)

theorem momentStep (d : Weight V) (i j : V) (t : ℝ) :
    mom (bond d t (ends i j)) (site i)=mom d (site i)+t*mom d (site j) := by
  rw [mstep]
  have e : ends i j=site i+site j := rfl
  have h : mom d (site i+ends i j)=mom d (site j) := by
    apply sum_congr rfl
    intro s _
    rw [e,chi_add,chi_add,←mul_assoc,chi_sq,one_mul]
  rw [h]

theorem oneEdge (w : Weight V) (i j : V) (t : ℝ) (hw : Ferro w) (p : 0≤t) (l : t<1) :
    mean w (site i)≤mean (bond w t (ends i j)) (site i) ∧
    mean (bond w t (ends i j)) (site i)≤mean w (site i)+t*mean w (site j) := by
  refine ⟨grows hw (Grows.more Grows.refl _ _ p l) _,?_⟩
  have z : Z w≤Z (bond w t (ends i j)) := by
    rw [Z,Z,mstep,zero_add]
    exact le_add_of_nonneg_right (mul_nonneg p (positive hw _))
  have d := Ferro.add t (ends i j) p l hw
  apply le_trans (div_le_div_of_nonneg_left (positive d (site i)) (zpos hw) z)
  rw [momentStep,mean,mean,add_div,mul_div_assoc]

theorem fieldDirect (w : Weight V) (i : V) (t : ℝ) (hw : Ferro w)
    (z : mom w (site i)=0) : mean (bond w t (site i)) (site i)=t := by
  have y : mom w (site i+site i)=Z w := by
    rw [mass]
    apply sum_congr rfl
    intro s _
    rw [chi_add,chi_sq,one_mul]
  have a : Z (bond w t (site i))=Z w := by
    rw [Z,mstep,zero_add,z,mul_zero,add_zero]
    rfl
  rw [mean,mstep,z,zero_add,y,a,mul_div_cancel_right₀ _ (zpos hw).ne']

#print axioms unitChi
#print axioms momentStep
#print axioms oneEdge
#print axioms fieldDirect
end
end Six227
