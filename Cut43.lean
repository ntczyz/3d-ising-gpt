import Density43
namespace Cut43
open BigOperators
variable {X : Type*}
def mass (I : Finset ℕ) (w : X → ℕ → ℝ) (s : ℝ) (f : X) :=
  ∑ j ∈ I, s^j*w f j

theorem tilt_upper (I : Finset ℕ) (w : X → ℕ → ℝ) (f : X) (k : Nat)
    (t u : ℝ) (ht : 0<t) (htu : t<u) (hw : ∀j ∈ I, 0≤w f j)
    (deg : ∀j ∈ I, k≤j) :
    mass I w t f ≤ (t/u)^k*mass I w u f := by
  unfold mass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hu : 0<u := lt_trans ht htu
  have hq : t/u < 1 := (div_lt_one hu).mpr htu
  have hpow : (t/u)^j ≤ (t/u)^k := by
    rcases (deg j hj).eq_or_lt with h|h
    · rw [h]
    · exact (pow_lt_pow_right_of_lt_one (by positivity) hq h).le
  calc t^j*w f j = (t/u)^j*(u^j*w f j) := by
         rw [div_pow]; field_simp; ring
       _ ≤ _ := mul_le_mul_of_nonneg_right hpow (mul_nonneg (by positivity) (hw j hj))

theorem tilt_lower (I : Finset ℕ) (w : X → ℕ → ℝ) (f : X) (k : Nat)
    (t u : ℝ) (hu : 0<u) (hut : u<t) (hw : ∀j ∈ I, 0≤w f j)
    (deg : ∀j ∈ I, j≤k) :
    mass I w t f ≤ (t/u)^k*mass I w u f := by
  unfold mass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hq : 1<t/u := (one_lt_div hu).mpr hut
  have hpow : (t/u)^j ≤ (t/u)^k := by
    rcases (deg j hj).eq_or_lt with h|h
    · rw [h]
    · exact (pow_lt_pow_right hq h).le
  calc t^j*w f j = (t/u)^j*(u^j*w f j) := by
         rw [div_pow]; field_simp; ring
       _ ≤ _ := mul_le_mul_of_nonneg_right hpow (mul_nonneg (by positivity) (hw j hj))

-- Rayleigh maxima on the same unit sphere; the Gram representation
-- puts the cutoff in the sum rather than in the admissible vectors.
theorem root_sandwich (lo hi ref : X → ℝ) (full trunc refMax scale : ℝ)
    (attain : ∃x, lo x+hi x=full) (attainL : ∃x, lo x=trunc)
    (hL : ∀x,lo x≤trunc) (hT : ∀x,lo x+hi x≤full)
    (hU : ∀x,ref x≤refMax) (hPos : ∀x,0≤hi x)
    (tilt : ∀x,hi x≤scale*ref x) (nonneg : 0≤scale) :
    0≤full-trunc ∧ full-trunc≤scale*refMax := by
  obtain ⟨x,hx⟩ := attain
  obtain ⟨y,hy⟩ := attainL
  constructor
  · linarith [hT y,hPos y]
  · linarith [hL x,tilt x,mul_le_mul_of_nonneg_left (hU x) nonneg]
end Cut43

