import Shell186Refined
import Tropical149

namespace Temp186
noncomputable section

theorem pressure_identity (p l g : ℝ) (h : 6*g = 2*p-l) :
    p=3*g+l/2 := by linarith

theorem energy_identity (u dp dl dg : ℝ) (h : 6*dg = 2*dp-dl) (p : dp = 3*u) :
    u=dg+dl/6 := by linarith

theorem variance (X u : ℝ) (sq : X^2 = 1) :
    (X-u)^2 = 1-u^2 - 2*u*(X-u) := by linarith only [sq]

theorem weight_jets (f4 : ℝ) (h : f4 = 3) : 1-2*f4 = -5 := by linarith

theorem invert_jet {R : Type*} [CommRing R] (a b : R) (h : a-2=0) (k : b-6*a-5=0) :
    a=2 ∧ b=17 := by
  rw [sub_eq_zero.mp h] at k
  exact ⟨sub_eq_zero.mp h,by have t := sub_eq_iff_eq_add.mp (sub_eq_zero.mp k); rw [t]; ring⟩

theorem normal_impossible {R : Type*} [CommRing R] [CharZero R] (a b : R)
    (_h2 : a=0) (h3 : b+2=0) (h5 : 17+2*b=0) : False := by
  rw [eq_neg_of_add_eq_zero_left h3] at h5
  have bad : (13:R)=0 := by
    calc
      _ = 17+2*(-2:R) := by ring
      _ = 0 := h5
  norm_num at bad

theorem shell_mismatch :
    (2*(8*(-2:ℤ))-8*8= -96) ∧
    (2*(8*(-5:ℤ)+28*(-2)^2)+(8*(-2))^2-(8*88+28*8^2) = -2096) := by
  norm_num

theorem branch_gap (j : ℤ) : 2 - 4*j ≠ 0 := by omega

theorem centered (m : ℝ) :
    vec (m+1) - vec m = slope m := by
  unfold vec slope
  ring

theorem low_order (m : ℝ) : 2*vec m - 4*m =
    (4*m^3-6*m^2-22*m+30)/3 := by unfold vec; ring

#print axioms pressure_identity
#print axioms energy_identity
#print axioms variance
#print axioms weight_jets
#print axioms invert_jet
#print axioms normal_impossible
#print axioms shell_mismatch
#print axioms branch_gap
#print axioms centered
#print axioms low_order
end
end Temp186
