import Lead211
namespace Ghost211
open PowerSeries
noncomputable section

def evenProxy (P : PowerSeries ℤ) : PowerSeries ℤ :=
  mk fun i => coeff ℤ i (P-1)/2

theorem even_iff (B P : PowerSeries ℤ) (h : theta P=B*P)
    (h0 : constantCoeff ℤ P=1) :
    (∀ a m : ℕ, (2:ℤ)^(a+1) ∣ coeff ℤ (2^a*m) B) ↔
      ∃ Q : PowerSeries ℤ, P=1+C ℤ 2*Q := by
  constructor
  · intro hv
    let Q := evenProxy P
    let R := 1+C ℤ 2*Q
    have hq : constantCoeff ℤ Q=0 := by
      rw [← coeff_zero_eq_constantCoeff]
      simp [Q,evenProxy,coeff_mk,coeff_zero_eq_constantCoeff_apply,h0]
    have hc : constantCoeff ℤ R=1 := by simp [R,hq]
    let V := invOfUnit R 1
    have hr : R*V=1 := mul_invOfUnit R 1 hc
    let T := theta R * V
    have ht : theta R=T*R := by
      change theta R = theta R * V * R
      rw [mul_assoc,mul_comm V,hr,mul_one]
    have ht' (a m : ℕ) : (2:ℤ)^(a+1) ∣ coeff ℤ (2^a*m) T := by
      have hx : T*(1+C ℤ (2*1)*Q) = C ℤ (2*1)*theta Q := by
        rw [mul_one,← ht,show R=1+C ℤ 2*Q from rfl,theta_add,theta_one,
          zero_add,theta_C]
      simpa only [mul_one] using ghost a m 1 T Q hx
    have hb : coeff ℤ 0 B=0 := by
      have e := congrArg (coeff ℤ 0) h
      rw [coeff_theta,lead_mul 0 B P (by simp),coeff_zero_eq_constantCoeff_apply P,
          h0,Nat.cast_zero,zero_mul,mul_one] at e
      exact e.symm
    refine ⟨Q,?_⟩
    change P=R
    apply sub_eq_zero.mp
    ext n
    rw [_root_.map_zero]
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hz : n=0
      · rw [hz,coeff_zero_eq_constantCoeff_apply,map_sub,h0,hc,sub_self]
      have hh := lead_ratio P R B T V n hr hc h ht hb ih
      have hd : (2:ℤ) ∣ coeff ℤ n (P-R) := by
        apply clear_index n _ hz
        intro a m hm
        rw [← hh,map_sub,hm]
        exact dvd_sub (hv a m) (ht' a m)
      have eq : coeff ℤ n (P-R) =
          coeff ℤ n (P-1) - 2*(coeff ℤ n (P-1)/2) := by
        rw [show P-R=P-1-C ℤ 2*Q by dsimp [R];ring,map_sub,coeff_C_mul]
        exact congrArg (fun v => coeff ℤ n (P-1) - 2*v) (coeff_mk n _)
      omega
  · rintro ⟨Q,rfl⟩ a m
    rw [theta_add,theta_one,zero_add,theta_C] at h
    simpa only [mul_one] using ghost a m 1 B Q (by simpa only [mul_one] using h.symm)

#print axioms even_iff
end
end Ghost211
