import Wire219
import Switch221
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false
namespace Interval221
noncomputable def P (x y : ℝ) := (x+y)/(1+x*y)

theorem P_comm (x y : ℝ) : P x y=P y x := by unfold P;rw [mul_comm x,add_comm x]
theorem P_pos (x y : ℝ) (a : 0≤x) (b : 0≤y) : 0≤P x y := by unfold P;positivity

theorem P_mul (x y : ℝ) (a : 0≤x) (b : 0≤y) : P x y*(1+x*y)=x+y :=
  div_mul_cancel₀ _ (by positivity)

theorem P_limit (x y : ℝ) (a : 0≤x) (b : 0≤y) : P x y≤x+y := by
  rw [←P_mul x y a b]
  exact le_mul_of_one_le_right (P_pos _ _ a b) (le_add_of_nonneg_right (mul_nonneg a b))

theorem P_one (x y : ℝ) (a : 0≤x) (b : x<1) (c : 0≤y) (d : y<1) : P x y<1 := by
  unfold P
  rw [div_lt_one (by positivity)]
  linarith only [mul_pos (sub_pos.mpr b) (sub_pos.mpr d)]

theorem P_range (x y : ℝ) (p : 0≤x) (r : x≤1) (q : 0≤y) (s : y≤1) :
    0≤P x y ∧ P x y≤1 ∧ P x y≤x+y := by
  refine ⟨P_pos _ _ p q,?_,P_limit _ _ p q⟩
  unfold P
  rw [div_le_one (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr s)]

theorem P_assoc (x y z : ℝ) (a : 0≤x) (b : 0≤y) (c : 0≤z) :
    P (P x y) z=P x (P y z) := by
  have u : 0<1+P x y*z := by have := P_pos _ _ a b;positivity
  have v : 0<1+x*P y z := by have := P_pos _ _ b c;positivity
  change (P x y+z)/(1+P x y*z)=(x+P y z)/(1+x*P y z)
  rw [div_eq_div_iff u.ne' v.ne']
  have a1 : 0<1+x*y := by positivity
  have a2 : 0<1+y*z := by positivity
  unfold P
  field_simp [a1.ne',a2.ne']
  ring

theorem P_gap (x y z : ℝ) (a : 0≤x) (b : 0≤y) (c : 0≤z) :
    (P y z-P x z)*((1+x*z)*(1+y*z))=(y-x)*(1-z^2) := by
  have e : 1/(1+x*z)*(1+x*z)=1 := div_mul_cancel₀ _ (by positivity)
  have f : 1/(1+y*z)*(1+y*z)=1 := div_mul_cancel₀ _ (by positivity)
  have w := Port219.doubleChange x z y z _ _ e f
  rw [show P y z=1/(1+y*z)*(y+z) by unfold P;ring,
      show P x z=1/(1+x*z)*(x+z) by unfold P;ring,w]
  rw [show 1/(1+x*z)*(1/(1+y*z))*((y-x)*(1-z*z)+(z-z)*(1-x*y))*
      ((1+x*z)*(1+y*z))=
      (1/(1+x*z)*(1+x*z))*(1/(1+y*z)*(1+y*z))*((y-x)*(1-z^2)) by ring,e,f,one_mul,one_mul]

#print axioms P_comm
#print axioms P_pos
#print axioms P_mul
#print axioms P_limit
#print axioms P_one
#print axioms P_range
#print axioms P_assoc
#print axioms P_gap
end Interval221
