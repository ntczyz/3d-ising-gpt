import Euler211
namespace Ghost211
open PowerSeries
noncomputable section

theorem tower (B U : PowerSeries ℤ) (d c : ℤ) (k : ℕ)
    (h : B*(1+C ℤ (2*d)*U)=C ℤ c*theta U) :
    ∃ V : PowerSeries ℤ,
      B*(1+C ℤ (2*(2^(k+1)*d))*V)=C ℤ c*theta V ∧
      ∃ W : PowerSeries ℤ, V=U+C ℤ d*U^2+C ℤ 2*W := by
  induction k with
  | zero =>
    refine ⟨_,?_,0,by rw [mul_zero,add_zero]⟩
    simpa only [zero_add,pow_one] using lift_step U B d c h
  | succ k ih =>
    obtain ⟨V,hv,W,hw⟩ := ih
    refine ⟨V+C ℤ (2^(k+1)*d)*V^2,?_,W+C ℤ (2^k*d)*V^2,?_⟩
    · rw [show (2:ℤ)^(k+1+1)*d=2*(2^(k+1)*d) by rw [pow_succ]; ring]
      exact lift_step V B _ c hv
    · rw [show (2:ℤ)^(k+1)*d=2*(2^k*d) by rw [pow_succ]; ring,map_mul]
      linear_combination hw

theorem ghost_digit (a m : ℕ) (d : ℤ) (B U : PowerSeries ℤ)
    (h : B*(1+C ℤ (2*d)*U)=C ℤ (2*d)*theta U) :
    (2:ℤ)^(a+2)*d ∣ coeff ℤ (2^a*m) B -
      2^(a+1)*d*m*coeff ℤ (2^a*m) (U+C ℤ d*U^2) := by
  obtain ⟨V,hv,W,hw⟩ := tower B U d _ a h
  have he := congrArg (coeff ℤ (2^a*m)) hv
  rw [mul_add,mul_one,mul_left_comm B,map_add,coeff_C_mul,coeff_C_mul,
    coeff_theta] at he
  have eq : coeff ℤ (2^a*m) V =
      coeff ℤ (2^a*m) (U+C ℤ d*U^2)+2*coeff ℤ (2^a*m) W := by
    rw [hw,map_add,coeff_C_mul]
  rw [eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at he
  refine ⟨m*coeff ℤ (2^a*m) W - coeff ℤ (2^a*m) (B*V),?_⟩
  simp only [pow_succ] at he ⊢
  linear_combination he

theorem ghost (a m : ℕ) (d : ℤ) (B U : PowerSeries ℤ)
    (h : B*(1+C ℤ (2*d)*U)=C ℤ (2*d)*theta U) :
    (2:ℤ)^(a+1)*d ∣ coeff ℤ (2^a*m) B := by
  obtain ⟨v,hv⟩ := ghost_digit a m d B U h
  refine ⟨m*coeff ℤ (2^a*m) (U+C ℤ d*U^2)+2*v,?_⟩
  rw [pow_succ _ (a+1)] at hv
  linear_combination hv

theorem transfer (a m : ℕ) (g f b c t : PowerSeries ℤ) (d : ℤ)
    (h : g=f*(1+C ℤ (2*d)*t)) (h₁ : theta g=b*g) (h₂ : theta f=c*f)
    (hf : f ≠ 0) :
    (2:ℤ)^(a+1)*d ∣ coeff ℤ (2^a*m) b - coeff ℤ (2^a*m) c := by
  rw [← map_sub]
  exact ghost a m d (b-c) t (ratio _ _ _ _ _ d h h₁ h₂ hf)

#print axioms tower
#print axioms ghost_digit
#print axioms ghost
#print axioms transfer
end
end Ghost211
