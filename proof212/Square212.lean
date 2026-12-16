import Central212
namespace Plane212
open Finset Nat

theorem shifted_product (m k : ℕ) :
    (4*(m:ℤ)) ∣ (∏ i ∈ range k, (2*(i:ℤ)+1+2*(m:ℤ)))^2 -
     (∏ i ∈ range k, (2*(i:ℤ)+1))^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨c,hc⟩ := ih
    rw [prod_range_succ,prod_range_succ]
    refine ⟨c*(2*(k:ℤ)+1+2*(m:ℤ))^2+
      (∏ i ∈ range k, (2*(i:ℤ)+1))^2*(2*(k:ℤ)+1+(m:ℤ)),?_⟩
    linear_combination (2*(k:ℤ)+1+2*(m:ℤ))^2 * hc

theorem cb_shift (m : ℕ) :
    (16*(m:ℤ)) ∣ (oddPart m:ℤ)^2 *
      ((centralBinom (2*m):ℤ)^2 - (centralBinom m:ℤ)^2) := by
  by_cases hm : m=0
  · simp [hm]
  have hh : (4*(m:ℤ)) ∣ (highPart m:ℤ)^2 - (oddPart m:ℤ)^2 := by
    unfold highPart oddPart
    push_cast
    exact shifted_product m m
  have h : (centralBinom (2*m):ℤ)*oddPart m =
      (centralBinom m:ℤ)*highPart m := by
    exact_mod_cast central_ratio m
  obtain ⟨x,hx⟩ := two_dvd_centralBinom_of_one_le (show 0<m by omega)
  obtain ⟨c,hc⟩ := hh
  refine ⟨(x:ℤ)^2*c,?_⟩
  rw [mul_sub,mul_comm ((oddPart m:ℤ)^2),← mul_pow,h,hx]
  push_cast
  linear_combination (2*(x:ℤ))^2*hc

theorem log_even (m : ℕ) :
    ∃ d : ℕ, d%2=1 ∧
      (16*(m:ℤ)) ∣ (d:ℤ) * ((centralBinom (2*m):ℤ)^2 - (centralBinom m:ℤ)^2) := by
  refine ⟨oddPart m ^ 2, ?_, ?_⟩
  · rw [sq,Nat.mul_mod,odd_den]
  · rw [Nat.cast_pow]
    exact cb_shift m

theorem plus_prefactor {R : Type} [CommRing R] (z : R) :
    (1+z^2)*(1-z)*(1+3*z)*(1+z)=(1+z^2)*(1-z^2)*(1+3*z) := by ring

theorem three_base {R : Type} [CommRing R] (z : R) :
    (1-z)^2*(1+5*z) - (1+z)^3 = 4*z^2*(z-3) := by ring

#print axioms shifted_product
#print axioms cb_shift
#print axioms log_even
#print axioms plus_prefactor
#print axioms three_base
end Plane212
