import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Grouped21
def theta (a b c : ℝ) := 1+a*b+a*c+b*c
theorem theta_minor (a b c : ℝ) :
    theta a b c - (b+c)*(a+c)=1-c^2 := by unfold theta; ring
theorem theta_den (a b c d : ℝ) :
    theta a b d-theta a b c=(a+b)*(d-c) := by unfold theta; ring
theorem theta_falls (u v c d : ℝ) (hu : 0<u) (huv : u≤v) (hc : 0≤c)
    (hcd : c<d) (hd : d≤1) :
    (1-d^2)/v^2 < (1-c^2)/u^2 := by

  have h1 : c^2 < d^2 := by nlinarith [mul_pos (sub_pos.mpr hcd) (by linarith : 0<d+c)]
  have h2 : u^2 ≤ v^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr huv) (by linarith : 0≤v+u)]
  have h3 : 0≤1-d^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hd) (by linarith : 0≤1+d)]
  calc
    _ ≤ (1-d^2)/u^2 := div_le_div_of_nonneg_left h3 (sq_pos_of_pos hu) h2
    _ < _ := (div_lt_div_right (sq_pos_of_pos hu)).2 (by linarith)
theorem cycle_rises (a x y : ℝ) :
    y*(1+a*x)^2-x*(1+a*y)^2=(y-x)*(1-a^2*x*y) := by ring

-- error e_j is N_j (p-q_Nj), d_j is N_j times extrapolation error.
theorem budget (e d : ℕ → ℝ) (s : ∀ j, d j=e (j+1)-e j) (j k : ℕ) :
    (∑ i ∈ Finset.range k, d (j+i))=e (j+k)-e j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, s, ← Nat.add_assoc]
    abel

-- h_j = H_Nj, and the representation is conditional only on the exact
-- two-scale relation. cap bounds the unseen normalized error.
theorem trunc (d g : ℕ → ℝ) (step : ∀ j, 2*d j=g j+d (j+1))
    (j k : ℕ) :
    (2:ℝ)^k*d j =
      (∑ i ∈ Finset.range k, (2:ℝ)^(k-1-i)*g (j+i))+d (j+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_right_comm, ih, add_mul, Finset.sum_mul, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hs : ∀ i ∈ Finset.range k, (2:ℝ)^(k-1-i)*g (j+i)*2 =
        (2:ℝ)^(k-i)*g (j+i) := by
      intro i hi
      have h : k-i=(k-1-i)+1 := by have := Finset.mem_range.mp hi; omega
      rw [h, pow_succ]; ring
    rw [Finset.sum_congr rfl hs]
    rw [Nat.add_succ]
    linarith [step (j+k)]
end Grouped21
