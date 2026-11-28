import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace SeamMoments29
open scoped BigOperators

-- Global flip of one independent tube reverses both odd factors, across both times.
theorem two_times (t a b c d : ℝ) :
    ((1+t*a+t^2*b)*(1+t*c+t^2*d)+(1-t*a+t^2*b)*(1-t*c+t^2*d))/2 =
    1+t^2*(b+d+a*c)+t^4*b*d := by ring

theorem variance {ι : Type*} (I : Finset ι) (w z : ι → ℝ) (m : ℝ)
    (one : ∑ i ∈ I, w i=1) (mean : ∑ i ∈ I, w i*z i=m) :
    ∑ i ∈ I, w i*(z i-m)^2 = (∑ i ∈ I, w i*(z i)^2)-m^2 := by
  calc
    _ = ∑ i ∈ I, ((w i*(z i)^2-(w i*z i)*(2*m))+w i*m^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,
        ← Finset.sum_mul,← Finset.sum_mul,mean,one]; ring

theorem ritz {ι : Type*} (I : Finset ι) (w z : ι → ℝ) (m L : ℝ)
    (one : ∑ i ∈ I, w i=1) (mean : ∑ i ∈ I, w i*z i=m) (hm : 0<m)
    (weights : ∀ i∈I, 0≤w i) (roots : ∀ i∈I, 0≤z i ∧ z i≤L)
    (spread : 0<∑ i ∈ I, w i*(z i-m)^2) :
    m < (∑ i ∈ I, w i*(z i)^2)/m ∧ (∑ i ∈ I, w i*(z i)^2)/m ≤ L := by
  constructor
  · apply (lt_div_iff hm).2
    rw [variance I w z m one mean] at spread
    nlinarith
  · apply (div_le_iff hm).2
    calc
      _ ≤ ∑ i ∈ I, (w i*z i)*L := by
        apply Finset.sum_le_sum
        intro i hi
        simpa only [pow_two, ← mul_assoc] using
          mul_le_mul_of_nonneg_left (roots i hi).2 (mul_nonneg (weights i hi) (roots i hi).1)
      _ = _ := by rw [← Finset.sum_mul,mean,mul_comm]
end SeamMoments29
