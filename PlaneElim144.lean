import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PlaneElim144
open scoped BigOperators

/-- The cavity message arctanh(t tanh θ) has derivative t(1-m²)/(1-t²m²). -/
theorem cavity_contraction (t m : ℝ) (ht : 0 ≤ t) (ht' : t < 1)
    (hm : m^2 ≤ 1) :
    0 ≤ t*(1-m^2)/(1-t^2*m^2) ∧ t*(1-m^2)/(1-t^2*m^2) ≤ t := by
  have tt : t^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr ht') (show 0 < 1+t by linarith)]
  have tm : t^2*m^2 ≤ t^2 := by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hm)]
  have hd : 0 < 1-t^2*m^2 := by linarith
  refine ⟨div_nonneg (mul_nonneg ht (sub_nonneg.mpr hm)) hd.le, (div_le_iff hd).2 ?_⟩
  nlinarith [mul_nonneg (mul_nonneg ht (sq_nonneg m)) (sub_nonneg.mpr tt.le)]

/-- For two opposite last-step states x and y, eliminate the immediate backtrack. -/
theorem directional_elimination {A : Type*} [CommRing A] (a b x y f : A)
    (hx : x=a*(f-y)) (hy : y=b*(f-x)) :
    (1-a*b)*x=(a-a*b)*f := by
  rw [hy] at hx
  linear_combination hx

/-- The decaying solution off the source on the horizontal line. -/
theorem line_kernel (a b r : ℝ) (h : a*r=b*(1+r^2)) (n : ℕ) :
    a*r^(n+1)=b*(r^n+r^(n+2)) := by
  simp only [pow_succ]
  linear_combination r^n*h

/-- Monotone brackets and an absolute pointwise logarithmic error survive
any positive sum over the retained three-dimensional spins. -/
theorem sum_enclosure {I : Type*} (s : Finset I) (l w h : I → ℝ)
    (hl : ∀ i∈s, l i ≤ w i) (hh : ∀ i∈s, w i ≤ h i) :
    ∑ i∈s, l i ≤ ∑ i∈s, w i ∧ ∑ i∈s, w i ≤ ∑ i∈s, h i :=
  ⟨Finset.sum_le_sum hl,Finset.sum_le_sum hh⟩

theorem relative_partition_bound {I : Type*} (s : Finset I) (a b w : I → ℝ) (bound : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hh : ∀ i∈s, a i ≤ b i*bound) :
    ∑ i∈s, w i*a i ≤ (∑ i∈s, w i*b i)*bound := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun i hi => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hh i hi) (hw i hi))

/-- Numerical bounds avoid rounding a square root or arctanh in the certificate.
At t=11/50, sqrt(d)>=551/1000 and K<=t/(1-t²). -/
theorem constants : let t : ℚ := 11/50; let a := 1-2*t+3*t^2;
    (551/1000 : ℚ)^2 ≤ a^2-4*t^2 ∧
    2*t/(a+551/1000) < 351/1000 ∧
    4*(t/(1-t^2))^2*(1-t^2)/(551/1000) < 2/5 ∧
    (4/5:ℚ)*(351/1000)^12 < 28/10^7 := by norm_num

#print axioms cavity_contraction
#print axioms directional_elimination
#print axioms line_kernel
#print axioms sum_enclosure
#print axioms relative_partition_bound
#print axioms constants
end PlaneElim144
