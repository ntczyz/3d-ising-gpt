import Cut43
import Mathlib.Analysis.Calculus.MeanValue
namespace Slope43
open Set
theorem single_bond (t s : ℝ) (hs : s=1 ∨ s= -1) (ht : 0<t) (h1 : t<1) :
    t*s/(1+t*s)=t*(s-t)/(1-t^2) := by
  have hp : 0<1-t^2 := by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+t by linarith)]
  have hz : 1+t*s ≠ 0 := by rcases hs with rfl|rfl <;> nlinarith
  apply (div_eq_div_iff hz hp.ne').2
  rcases hs with rfl|rfl <;> ring

theorem secant (g : ℝ → ℝ) {a b lo hi : ℝ} (hab : a<b)
    (hcont : ContinuousOn g (Icc a b)) (hdiff : DifferentiableOn ℝ g (Ioo a b))
    (bounds : ∀s∈Ioo a b,lo≤deriv g s ∧ deriv g s≤hi) :
    lo*(b-a)≤g b-g a ∧ g b-g a≤hi*(b-a) := by
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope g hab hcont hdiff
  have h := bounds s hs
  rw [he] at h
  exact ⟨(le_div_iff (sub_pos.mpr hab)).1 h.1,(div_le_iff (sub_pos.mpr hab)).1 h.2⟩

-- Compare two vertical kernels at an arbitrary number of identical/mismatched sites.
theorem kernel_ratio (t u : ℝ) (ht : 0<t) (hu : t≤u) (hu1 : u≤1) (i j : Nat) :
    (1+u)^i*(1-u)^j ≤ ((1+u)/(1+t))^(i+j)*((1+t)^i*(1-t)^j) := by
  have huu : 0<u := lt_of_lt_of_le ht hu
  have hpos : 0<1+t := by linarith
  have h : 1-u ≤ (1+u)/(1+t)*(1-t) := by
    rw [div_mul_eq_mul_div, le_div_iff hpos]
    nlinarith
  have hh := pow_le_pow_left (sub_nonneg.mpr hu1) h j
  have he : 1+u=(1+u)/(1+t)*(1+t) := by field_simp
  calc _ ≤ (1+u)^i*((1+u)/(1+t)*(1-t))^j :=
        mul_le_mul_of_nonneg_left hh (by positivity)
       _ = _ := by
         conv_lhs => lhs; rw [he]
         rw [pow_add,mul_pow,mul_pow]; ring
end Slope43

