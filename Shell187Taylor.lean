import MovingPole148

namespace Jet187
open PowerSeries Finset
open scoped BigOperators
noncomputable section

variable {R : Type*} [CommRing R]
variable (σ : PowerSeries R →+* PowerSeries R)

theorem change_parameter (hc : ∀ c, σ (C R c) = C R c) (n : ℕ)
    (h : X^n ∣ σ X - X) (f : PowerSeries R) : X^n ∣ σ f - f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    let c := constantCoeff R f
    have div : X ∣ f - C R c := by rw [X_dvd_iff,map_sub,constantCoeff_C,sub_self]
    obtain ⟨g,hg⟩ := div
    have e := ih (dvd_trans (pow_dvd_pow X (Nat.le_succ n)) h) g
    have split : σ f - f = (σ X-X) * σ g + X * (σ g-g) := by
      rw [sub_eq_iff_eq_add.mp hg,map_add,map_mul,hc]
      ring
    rw [split]
    apply dvd_add (dvd_mul_of_dvd_left h _)
    rw [pow_succ']
    exact mul_dvd_mul_left X e

theorem unit_power {q u : PowerSeries R} (hu : q ∣ u-1) (p : ℕ) :
    q ∣ u^p-1 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [show u^(p+1)-1=(u^p-1)*u+(u-1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ih u) hu

/-- Applied to f = K^p b_j, u = K/H(K).  The exponent p may depend on
    j without any upper bound.  g_i are the regularized mixed moments. -/
theorem preserve_strip {I : Type*} [Fintype I]
    (hc : ∀ c, σ (C R c) = C R c) (n : ℕ) (h : X^n ∣ σ X-X)
    (f u : PowerSeries R) (hu : X^n ∣ u-1)
    (a g : I → PowerSeries R) (ha : ∀ i, X^n ∣ a i)
    (p k : ℕ) (hk : k<n) :
    coeff R k (u^p * σ f + ∑ i, a i * g i) = coeff R k f := by
  have hf := change_parameter σ hc n h f
  have he : X^n ∣ u^p * σ f - f := by
    rw [show u^p * σ f - f = (u^p - 1)*σ f + (σ f - f) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (unit_power hu p) _) hf
  have hs : X^n ∣ ∑ i, a i * g i :=
    Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_left (ha i) _)
  apply sub_eq_zero.mp
  rw [← map_sub,add_sub_right_comm]
  exact X_pow_dvd_iff.mp (dvd_add he hs) k hk

#print axioms change_parameter
#print axioms unit_power
#print axioms preserve_strip
end
end Jet187
