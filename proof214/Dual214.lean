import Kernel202

namespace Boundary214
open Kernel202
noncomputable section

def pressure (a b t u : ℝ) := (t*b-u*a)/(t-u)
def ordered (a b t u : ℝ) := (a-b)/(t-u)

theorem twice_ratio {n : ℝ} (hn : 1 ≤ n) :
    0 < mass (2*n) ∧ mass (2*n) ≤ 2/3*mass n := by
  have a : 0<n := by linarith
  have b : 1/(2*n) ≤ 2/3*(1/n) := by
    rw [← mul_div_assoc, div_le_div_iff (by positivity) a]
    linarith
  have c : 1/(2*n+1) ≤ 2/3*(1/(n+1)) := by
    rw [← mul_div_assoc, div_le_div_iff (by positivity) (by positivity)]
    linarith
  unfold mass
  exact ⟨by positivity,by linarith⟩

theorem extrapolate {a b m p ε t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (gap : u < t) (ha : |a - (p+t*m)| ≤ ε*t) (hb : |b-(p+u*m)| ≤ ε*u) :
    |pressure a b t u-p| ≤ 2*t*u*ε/(t-u) := by
  have g : 0 < t-u := by linarith
  rw [pressure,div_sub' _ _ _ g.ne',abs_div,abs_of_pos g]
  apply div_le_div_of_nonneg_right _ g.le
  rw [abs_le] at ha hb ⊢
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ha.2 hu,mul_le_mul_of_nonneg_left hb.1 ht]
  · linarith only [mul_le_mul_of_nonneg_left ha.1 hu,mul_le_mul_of_nonneg_left hb.2 ht]

theorem readMag {a b m p ε t u : ℝ} (gap : u < t)
    (ha : |a - (p+t*m)| ≤ ε*t) (hb : |b-(p+u*m)| ≤ ε*u) :
    |ordered a b t u-m| ≤ ε*(t+u)/(t-u) := by
  have g : 0 < t-u := by linarith
  rw [ordered,div_sub' _ _ _ g.ne',abs_div,abs_of_pos g]
  apply div_le_div_of_nonneg_right _ g.le
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith

theorem coupled {a b m p ε n : ℝ} (hn : 1 ≤ n) (he : 0 ≤ ε)
    (ha : |a - (p+mass n*m)| ≤ ε*mass n)
    (hb : |b - (p+mass (2*n)*m)| ≤ ε*mass (2*n)) :
    |pressure a b (mass n) (mass (2*n))-p| ≤ 4*ε/n ∧
    |ordered a b (mass n) (mass (2*n))-m| ≤ 5*ε := by
  obtain ⟨hu,hr⟩ := twice_ratio hn
  have ht : 0 ≤ mass n := by linarith
  have gap : 0 < mass n - mass (2*n) := by linarith
  constructor
  · refine (extrapolate ht hu.le (by linarith) ha hb).trans ?_
    refine le_trans (b := 4*ε*mass n) ?_ ?_
    · rw [div_le_iff gap]
      linarith only [mul_le_mul_of_nonneg_left hr (mul_nonneg he ht)]
    · rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (mass_bound n hn).2 (by positivity)
  · refine (readMag (by linarith) ha hb).trans ?_
    rw [div_le_iff gap]
    linarith only [mul_le_mul_of_nonneg_left hr he]

#print axioms twice_ratio
#print axioms extrapolate
#print axioms readMag
#print axioms coupled
end
end Boundary214
