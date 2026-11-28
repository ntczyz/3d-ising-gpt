import Rates43
namespace Multi43
theorem center_admissible (a b : ℝ) (ha : 0<a) (hb : 0<b) (hab : a*b≤1) :
    0<2*a*b/(a+b) ∧ 2*a*b/(a+b)≤1 := by
  constructor
  · positivity
  · apply (div_le_one (by positivity)).2
    by_contra hn
    have hpos : 0<2*a*b+(a+b) := by positivity
    have hdiff : 0<2*a*b-(a+b) := by linarith
    nlinarith [mul_pos hpos hdiff, sq_nonneg (a-b),
      mul_nonneg (show 0≤a*b by positivity) (sub_nonneg.mpr hab)]

theorem center_kernel (a b x : ℝ) (ha : 0<a) (hab : a≤b) (hx : a≤x ∧ x≤b) :
    |x-(2*a*b)/(a+b)| ≤ (b-a)/(a+b)*x := by
  have hp : 0<a+b := by linarith
  have he : x-2*a*b/(a+b)=((a+b)*x-2*a*b)/(a+b) := by field_simp;ring
  rw [he,abs_div,abs_of_pos hp,div_mul_eq_mul_div]
  exact (div_le_div_right hp).2 (Grade43.multi_center a b ha hab x hx)
end Multi43
