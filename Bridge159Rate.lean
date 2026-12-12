import Bridge159
import Mathlib.Analysis.Calculus.MeanValue
open Real
noncomputable section
namespace Bridge159
def slope (K h : ℝ) := (tanh (h+K)-tanh (h-K))/2

theorem denom (K h : ℝ) :
    cosh (h+K) * cosh (h-K)= (cosh K)^2+(sinh h)^2 := by
  rw [cosh_add,cosh_sub]
  have e := cosh_sq_sub_sinh_sq K
  have f := cosh_sq_sub_sinh_sq h
  calc
    _ = (cosh h)^2*(cosh K)^2 - (sinh h)^2*(sinh K)^2 := by ring
    _ = _ := by
      rw [show (cosh h)^2=1+(sinh h)^2 by linarith,show (sinh K)^2=(cosh K)^2-1 by linarith]
      ring

theorem slope_eq (K h : ℝ) :
    slope K h = sinh K * cosh K / ((cosh K)^2+(sinh h)^2) := by
  have e : sinh (h+K)*cosh (h-K) - sinh (h-K)*cosh (h+K) = 2*(sinh K * cosh K) := by
    rw [sinh_add,sinh_sub,cosh_add,cosh_sub]
    calc
      _ = 2*(sinh K*cosh K)*(cosh h^2-sinh h^2) := by ring
      _ = _ := by rw [cosh_sq_sub_sinh_sq,mul_one]
  rw [slope,tanh_eq_sinh_div_cosh,tanh_eq_sinh_div_cosh,
    div_sub_div _ _ (cosh_pos _).ne' (cosh_pos _).ne',mul_comm (cosh (h+K)) (sinh (h-K)),e,denom]
  ring

theorem slope_bound {K : ℝ} (ht : 0≤tanh K) (h : ℝ) : |slope K h|≤tanh K := by
  have pos := cosh_pos K
  have p : 0≤sinh K := by
    rw [tanh_eq_sinh_div_cosh] at ht
    simpa only [zero_mul] using (le_div_iff pos).mp ht
  rw [slope_eq,abs_of_nonneg (by positivity),tanh_eq_sinh_div_cosh,
    div_le_div_iff (by positivity) pos]
  nlinarith [mul_nonneg p (sq_nonneg (sinh h))]

def transfer (K h : ℝ) := (log (cosh (h+K))-log (cosh (h-K)))/2

theorem contraction {K : ℝ} (ht : 0≤tanh K)
    (diff : ∀ h,HasDerivAt (transfer K) (slope K h) h) (x y : ℝ) :
    |transfer K x-transfer K y| ≤ tanh K * |x-y| := by
  have bound (u v : ℝ) (hu : v<u) :
      |transfer K u-transfer K v| ≤ tanh K * |u-v| := by
    obtain ⟨a,_,e⟩ := exists_hasDerivAt_eq_slope _ _ hu
      (continuous_iff_continuousAt.mpr fun h => (diff h).continuousAt).continuousOn
      (fun z _ => diff z)
    have w := slope_bound ht a
    rw [e,abs_div] at w
    exact (div_le_iff (abs_pos.mpr (sub_ne_zero.mpr hu.ne'))).mp w
  rcases lt_trichotomy x y with h|h|h
  · rw [abs_sub_comm,abs_sub_comm x]
    exact bound y x h
  · simp [h]
  · exact bound x y h

#print axioms slope_bound
#print axioms contraction
end Bridge159
