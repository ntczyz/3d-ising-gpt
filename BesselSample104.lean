import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace BesselSample104
open Filter BigOperators
noncomputable section

def correction (k : ℕ) (x : ℝ) (j : ℕ) :=
  ((x^2)^j/(Nat.factorial j:ℝ))*((Nat.factorial k:ℝ)/Nat.factorial (k+j))
def cap (x : ℝ) := ∑' j : ℕ, (x^2)^j/(Nat.factorial j:ℝ)
/-- k! times the standard series of I_k(2x). -/
def scaled (k : ℕ) (x : ℝ) := x^k*∑' j, correction k x j

theorem correction_bound (k j : ℕ) (x : ℝ) :
    0≤correction k x j ∧ correction k x j ≤ (x^2)^j/(Nat.factorial j:ℝ) := by
  have pos (n : ℕ) : (0:ℝ)<Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  have h : (Nat.factorial k:ℝ)≤Nat.factorial (k+j) := by
    exact_mod_cast Nat.factorial_le (by omega : k≤k+j)
  unfold correction
  exact ⟨by positivity,mul_le_of_le_one_right (by positivity) ((div_le_one (pos _)).2 h)⟩


theorem scaled_bounds (k : ℕ) (x : ℝ) (hx : 0≤x) :
    x^k≤scaled k x ∧ scaled k x≤x^k*cap x := by
  have nn (j) := (correction_bound k j x).1
  have summ := Summable.of_nonneg_of_le nn (fun j => (correction_bound k j x).2)
    (Real.summable_pow_div_factorial (x^2))
  have first := le_tsum summ 0 (fun j _ => nn j)
  have pos : (Nat.factorial k:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero k
  simp [correction,pos] at first
  exact ⟨le_mul_of_one_le_right (pow_nonneg hx _) first,
    mul_le_mul_of_nonneg_left (tsum_le_tsum (fun j => (correction_bound k j x).2) summ
      (Real.summable_pow_div_factorial (x^2))) (pow_nonneg hx _)⟩

theorem smaller (x y : ℝ) (hx : 0≤x) (hxy : x<y) :
    Tendsto (fun k => scaled k x/scaled k y) atTop (nhds 0) := by
  have hy := hx.trans_lt hxy
  have tend := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hx hy.le)
    ((div_lt_one hy).2 hxy)).mul_const (cap x)
  apply squeeze_zero _ _ (by simpa using tend)
  · intro k
    exact div_nonneg ((pow_nonneg hx _).trans (scaled_bounds k x hx).1)
      ((pow_nonneg hy.le _).trans (scaled_bounds k y hy.le).1)
  · intro k
    have bound := div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hx k)
      (tsum_nonneg (fun j => by positivity : ∀ j : ℕ, 0≤(x^2)^j/(Nat.factorial j:ℝ))))
      (pow_pos hy k) (scaled_bounds k y hy.le).1
    calc
      _ ≤ (x^k*cap x)/scaled k y := div_le_div_of_nonneg_right (scaled_bounds k x hx).2
        ((pow_nonneg hy.le _).trans (scaled_bounds k y hy.le).1)
      _ ≤ _ := by simpa [div_pow,mul_div_right_comm] using bound

theorem independent (m : ℕ) (x : ℕ → ℝ) (hx : ∀ i,0<x i) (inc : StrictMono x)
    (c : ℕ → ℝ) (rel : ∀ k, ∑ i ∈ Finset.range (m+1), c i*scaled k (x i)=0) :
    c m=0 := by
  have pos (k) : 0<scaled k (x m) := (pow_pos (hx _) _).trans_le (scaled_bounds k _ (hx _).le).1
  have sumlim := tendsto_finset_sum (Finset.range m) (f:=fun i k => c i*(scaled k (x i)/scaled k (x m)))
    (fun i hi => (smaller _ _ (hx i).le (inc (Finset.mem_range.mp hi))).const_mul (c i))
  have zero : Tendsto (fun k => ∑ i ∈ Finset.range m,c i*(scaled k (x i)/scaled k (x m)))
      atTop (nhds 0) := by simpa using sumlim
  have eq (k) : (∑ i ∈ Finset.range m,c i*(scaled k (x i)/scaled k (x m))) = -c m := by
    have h := rel k
    rw [Finset.sum_range_succ] at h
    simp only [←mul_div_assoc,←Finset.sum_div]
    apply (div_eq_iff (pos k).ne').2
    linarith only [h]
  simp only [eq] at zero
  linarith only [tendsto_nhds_unique zero tendsto_const_nhds]

end
end BesselSample104



