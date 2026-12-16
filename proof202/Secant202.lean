import Tails202
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.LinearCombination
namespace Secant202
open Kernel202
noncomputable section

def rho (m : ℝ) := 1/(64*m^2)
def shift (m : ℝ) := Real.log (1+rho m)/4

theorem step_size (m : ℝ) (hm : 1≤m) :
    0<shift m ∧ Real.sqrt (shift m)≤1/(16*m) ∧
    0≤1-4*shift m/rho m ∧ 1-4*shift m/rho m≤rho m := by
  have p : 0<rho m := by unfold rho;positivity
  have pl : 0<1+rho m := by positivity
  have l := Real.log_le_sub_one_of_pos (inv_pos.mpr pl)
  rw [Real.log_inv] at l
  have u := Real.log_le_sub_one_of_pos pl
  have pd : 0<shift m := div_pos (Real.log_pos (by linarith)) (by norm_num)
  refine ⟨pd,?_,?_,?_⟩
  · apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [shift,show (1/(16*m))^2=rho m/4 by unfold rho;ring]
    linarith
  · rw [sub_nonneg,div_le_iff p,shift];linarith
  · have i : (1+rho m)⁻¹≤1-rho m+(rho m)^2 := by
      rw [inv_eq_one_div,div_le_iff pl]
      linarith only [pow_nonneg p.le 3]
    rw [sub_le_comm,le_div_iff p,shift]
    linarith only [l,i]

theorem amplification (m e : ℝ) (hm : 1≤m) (he : |e|≤5/2*mass (m^3)) :
    |4/(3*rho m)*e| ≤ 640/(3*m) := by
  have pp : 0<rho m := by unfold rho;positivity
  have h1 : 1≤m^3 := one_le_pow_of_one_le hm _
  have h := he.trans (mul_le_mul_of_nonneg_left (mass_bound _ h1).2 (by norm_num))
  rw [abs_mul,abs_of_pos (by positivity : 0<4/(3*rho m))]
  apply le_trans (mul_le_mul_of_nonneg_left h (by positivity : 0≤4/(3*rho m)))
  unfold rho
  apply le_of_eq
  field_simp
  ring

set_option maxHeartbeats 500000 in
theorem total {m U S A B P Q : ℝ} (hm : 1≤m)
    (range : 0≤S ∧ S≤1) (sec : A-B=3*shift m*(S-1))
    (h : |U-S|≤9100*Real.sqrt (shift m))
    (a : -3/2*mass (m^3)≤A-P ∧ A-P≤mass (m^3))
    (b : -3/2*mass (m^3)≤B-Q ∧ B-Q≤mass (m^3)) :
    |1+4/(3*rho m)*(P-Q)-U|≤783/m := by
  have pp : 0<rho m := by unfold rho;positivity
  obtain ⟨_,sq,lo,hi⟩ := step_size m hm
  have v := amplification m (P-Q-(A-B)) hm (by rw [abs_le];constructor <;> linarith only [a,b])
  have eq : 1+4/(3*rho m)*(P-Q)-U =
      (1-4*shift m/rho m)*(1-S)+4/(3*rho m)*(P-Q-(A-B))-(U-S) := by
    have z : 4/(3*rho m)*(3*shift m)=4*shift m/rho m := by
      field_simp
      ring
    rw [sec]
    linear_combination (S-1)*z
  have t : 0≤(1-4*shift m/rho m)*(1-S) := mul_nonneg lo (sub_nonneg.mpr range.2)
  have s : (1-4*shift m/rho m)*(1-S)≤rho m :=
    (mul_le_of_le_one_right lo (sub_le_self _ range.1)).trans hi
  have r : rho m≤1/(64*m) := by
    unfold rho
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [hm])
  have budget : 1/(64*m)+640/(3*m)+9100*(1/(16*m))≤783/m := by
    apply le_trans _ (div_le_div_of_nonneg_right
      (show (1:ℝ)/64+640/3+9100/16≤783 by norm_num) (by positivity : 0≤m))
    apply le_of_eq
    field_simp
    ring
  have hv := abs_le.mp v
  have hu := abs_le.mp (h.trans (mul_le_mul_of_nonneg_left sq (by norm_num)))
  rw [eq,abs_le]
  constructor <;> linarith only [budget,hv,hu,s,r,t,le_trans t s]

#print axioms step_size
#print axioms amplification
#print axioms total
end
end Secant202
