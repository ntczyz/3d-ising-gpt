import Tower211
namespace Ghost211
open PowerSeries
noncomputable section

theorem lead_mul (n : ℕ) (D V : PowerSeries ℤ)
    (lo : ∀ i, i<n → coeff ℤ i D=0) :
    coeff ℤ n (D*V) = coeff ℤ n D * coeff ℤ 0 V := by
  rw [coeff_mul,Finset.sum_eq_single (n,0)]
  · rintro ⟨i,j⟩ h e
    have hij : i+j=n := Finset.mem_antidiagonal.mp h
    have hi : i<n := by
      by_contra he
      exact e (Prod.ext (show i=n by omega) (show j=0 by omega))
    exact mul_eq_zero_of_left (lo _ hi) _
  · simp

theorem clear_index (n : ℕ) (t : ℤ) (hn : n≠0)
    (h : ∀ a m : ℕ, n=2^a*m → (2:ℤ)^(a+1) ∣ n*t) : (2:ℤ) ∣ t := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n%2=0
    · let k := n/2
      have hk : n=2*k := by dsimp [k]; omega
      apply ih k (by omega) (by omega)
      intro a m hm
      have v := h (a+1) m (by rw [hk,hm,pow_succ]; ring)
      rw [hk,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,pow_succ' _ (a+1)] at v
      exact (mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp v
    · have v := h 0 n (by simp)
      simp only [zero_add,pow_one] at v
      obtain ⟨k,hk⟩ : ∃ k : ℤ, (n:ℤ) = 2*k+1 := ⟨↑(n/2),by omega⟩
      obtain ⟨c,hc⟩ := v
      refine ⟨c-k*t,?_⟩
      rw [hk] at hc
      linear_combination hc

theorem lead_ratio (P R H T V : PowerSeries ℤ) (n : ℕ)
    (hr : R*V=1) (hc : constantCoeff ℤ R=1)
    (hp : theta P=H*P) (ht : theta R=T*R)
    (h0 : coeff ℤ 0 H=0)
    (lo : ∀ i, i<n → coeff ℤ i (P-R)=0) :
    coeff ℤ n (H-T) = n * coeff ℤ n (P-R) := by
  have hv : coeff ℤ 0 V = 1 := by
    have h := congrArg (constantCoeff ℤ) hr
    rw [map_mul,hc,one_mul,map_one] at h
    rwa [coeff_zero_eq_constantCoeff]
  have eq : H-T=theta (P-R)*V-(P-R)*(H*V) := by
    have e : theta (P-R)=theta P-theta R := by
      simp only [theta,map_sub,mul_sub]
    rw [e,hp,ht]
    linear_combination (T-H)*hr
  rw [eq,map_sub,lead_mul n _ _ (fun i hi => by rw [coeff_theta,lo i hi,mul_zero]),
    lead_mul n _ _ lo,hv,coeff_theta,lead_mul 0 H V (by simp),h0]
  ring

#print axioms lead_mul
#print axioms clear_index
#print axioms lead_ratio
end
end Ghost211
