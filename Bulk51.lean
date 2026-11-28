import Trees50
namespace Bulk51
theorem ratio_value {K : Type*} [Field K] (n d t inv : K)
    (hi : d*inv=1) (ht : n-d*t=0) : n/d=t := by
  have hd : d ≠ 0 := by intro e; rw [e,zero_mul] at hi; exact zero_ne_one hi
  apply (div_eq_iff hd).mpr
  linear_combination ht
theorem arms3 {K : Type*} [Field K] [CharZero K] (h : K) (hz : (h^2 - h + 1)=0) :
    (h/(1-h^2))^3*((1 : K)*(h^2/(1-h^2)) + (-3 : K)*(h^3/(1-h^3)) + (3 : K)*(h^4/(1-h^4)) + (-1 : K)*(h^5/(1-h^5)))=(1/18 : K) := by
  have e0 : (h)/(1 - h^2)=(2*h/3 - 1/3) := by
    apply ratio_value _ _ _ (h/3 + 1/3)
    · linear_combination (-h/3 - 2/3)*hz
    · linear_combination (2*h/3 + 1/3)*hz
  have e1 : (h^2)/(1 - h^2)=(h/3 - 2/3) := by
    apply ratio_value _ _ _ (h/3 + 1/3)
    · linear_combination (-h/3 - 2/3)*hz
    · linear_combination (h/3 + 2/3)*hz
  have e2 : (h^3)/(1 - h^3)=(-1/2) := by
    apply ratio_value _ _ _ (1/2)
    · linear_combination (-h/2 - 1/2)*hz
    · linear_combination (h/2 + 1/2)*hz
  have e3 : (h^4)/(1 - h^4)=(-h/3 - 1/3) := by
    apply ratio_value _ _ _ (2/3 - h/3)
    · linear_combination (h^3/3 - h^2/3 - 2*h/3 - 1/3)*hz
    · linear_combination (-h^3/3 + h^2/3 + 2*h/3 + 1/3)*hz
  have e4 : (h^5)/(1 - h^5)=(-h) := by
    apply ratio_value _ _ _ (1 - h)
    · linear_combination (h^4 - h^2 - h)*hz
    · linear_combination (-h^4 + h^2 + h)*hz
  rw [e0, e1, e2, e3, e4]
  linear_combination (8*h^2/81 - 8*h/81 - 4/81)*hz
theorem arms4 {K : Type*} [Field K] [CharZero K] (h : K) (hz : (h^4 + 1)=0) :
    (h/(1-h^2))^4*((1 : K)*(h^2/(1-h^2)) + (-4 : K)*(h^3/(1-h^3)) + (6 : K)*(h^4/(1-h^4)) + (-4 : K)*(h^5/(1-h^5)) + (1 : K)*(h^6/(1-h^6)))=(0 : K) := by
  have e0 : (h)/(1 - h^2)=(h^3/2 + h/2) := by
    apply ratio_value _ _ _ (h^2/2 + 1/2)
    · linear_combination (-1/2)*hz
    · linear_combination (h/2)*hz
  have e1 : (h^2)/(1 - h^2)=(h^2/2 - 1/2) := by
    apply ratio_value _ _ _ (h^2/2 + 1/2)
    · linear_combination (-1/2)*hz
    · linear_combination (1/2)*hz
  have e2 : (h^3)/(1 - h^3)=(h^3/2 - h^2/2 + h/2 - 1/2) := by
    apply ratio_value _ _ _ (h^3/2 - h^2/2 + h/2 + 1/2)
    · linear_combination (-h^2/2 + h/2 - 1/2)*hz
    · linear_combination (h^2/2 - h/2 + 1/2)*hz
  have e3 : (h^4)/(1 - h^4)=(-1/2) := by
    apply ratio_value _ _ _ (1/2)
    · linear_combination (-1/2)*hz
    · linear_combination (1/2)*hz
  have e4 : (h^5)/(1 - h^5)=(-h^3/2 + h^2/2 - h/2 - 1/2) := by
    apply ratio_value _ _ _ (-h^3/2 + h^2/2 - h/2 + 1/2)
    · linear_combination (h^4/2 - h^3/2 + h^2/2 - h/2 - 1/2)*hz
    · linear_combination (-h^4/2 + h^3/2 - h^2/2 + h/2 + 1/2)*hz
  have e5 : (h^6)/(1 - h^6)=(-h^2/2 - 1/2) := by
    apply ratio_value _ _ _ (1/2 - h^2/2)
    · linear_combination (h^4/2 - h^2/2 - 1/2)*hz
    · linear_combination (-h^4/2 + h^2/2 + 1/2)*hz
  rw [e0, e1, e2, e3, e4, e5]
  linear_combination (0)*hz
end Bulk51
namespace Bulk51
theorem stationary_flow (ds dt fs ft lam v : ℝ)
    (hd : ds ≠ 0) (ht : dt ≠ 0) (hs : fs ≠ 0) (hu : ft ≠ 0) (hl : lam ≠ 0) :
    fs^2/ds*(ds*v*ft/(lam*fs))=ft^2/dt*(dt*v*fs/(lam*ft)) := by
  field_simp [hd,ht,hs,hu,hl]; ring

theorem subleading_tripods :
    (65/648 : ℚ) + 4*(1/18)^2 = 73/648 := by norm_num
end Bulk51
