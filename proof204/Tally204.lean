import Separation204

namespace Rim204
open Finset PowerSeries
open scoped BigOperators
noncomputable section

abbrev Counts := PowerSeries ℕ

def wt (p : Counts) (x : ℝ) (n : ℕ) : ℝ := ((coeff ℕ n p : ℕ):ℝ)*x^n
def tally (p : Counts) (x : ℝ) (N : ℕ) := ∑ n ∈ range (N+1), wt p x n

lemma wt_nonneg (p : Counts) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ wt p x n := by
  unfold wt
  positivity

lemma tally_nonneg (p : Counts) {x : ℝ} (hx : 0 ≤ x) (N : ℕ) : 0 ≤ tally p x N :=
  sum_nonneg (fun i _ => wt_nonneg p hx i)

lemma tally_mono (p : Counts) {x : ℝ} (hx : 0 ≤ x) : Monotone (tally p x) := by
  intro m n h
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h))
    (fun i _ _ => wt_nonneg _ hx i)

lemma wt_conv (p q : Counts) (x : ℝ) (n : ℕ) :
    wt (p*q) x n = ∑ i ∈ range (n+1), wt p x i * wt q x (n-i) := by
  simp only [wt,coeff_mul,Nat.cast_sum,Nat.cast_mul,sum_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (coeff ℕ i p:ℝ) * (coeff ℕ j q:ℝ) * x^n)]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  have e : x^n = x^i*x^(n-i) := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
  rw [e]
  ring

theorem tally_product (p q : Counts) (x : ℝ) (N : ℕ) :
    tally (p*q) x N = ∑ i ∈ range (N+1), wt p x i * tally q x (N-i) := by
  unfold tally
  simp_rw [wt_conv p q x]
  rw [sum_range_diag_flip (N+1) (fun i j => wt p x i * wt q x j)]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [show N+1-i=N-i+1 by omega,mul_sum]

theorem tally_mul_le (p q : Counts) {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    tally (p*q) x N ≤ tally p x N * tally q x N := by
  rw [tally_product,show tally p x N = ∑ i ∈ range (N+1), wt p x i from rfl,sum_mul]
  exact sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (tally_mono q hx (Nat.sub_le _ _)) (wt_nonneg p hx i)

def factor (d : ℕ) : Counts := PowerSeries.mk fun n => if d ∣ n then 1 else 0

lemma factor_stable (p : Counts) {n d : ℕ} (h : n < d) :
    coeff ℕ n (factor d * p) = coeff ℕ n p := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff ℕ i (factor d) * coeff ℕ j p)]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp [factor]
  · intro i hi nei
    rw [mem_range] at hi
    have nd : ¬ d ∣ i := fun dvd => (by have := Nat.le_of_dvd (by omega : 0<i) dvd; omega)
    simp [factor,nd]

lemma geom_upper {x : ℝ} (hx : 0 ≤ x) (hy : x < 1) (N : ℕ) :
    (∑ i ∈ range N, x^i) ≤ 1/(1-x) := by
  rw [le_div_iff (sub_pos.mpr hy),geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hx _)

theorem tally_geom_factor (d : ℕ) (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) (hy : x < 1)
    (N : ℕ) : tally (factor d) x N ≤ Real.exp (x^d/(1-x)) := by
  have cut : ∑ i ∈ range d, wt (factor d) x i = 1 := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr hd)]
    · simp [wt,factor]
    · intro i hi ne
      rw [mem_range] at hi
      have nd : ¬ d ∣ i := fun dvd => hi.not_le (Nat.le_of_dvd (by omega) dvd)
      simp [wt,factor,nd]
  refine le_trans ?_ (Real.add_one_le_exp _)
  have inc := tally_mono (factor d) hx (Nat.le_add_right N d)
  refine inc.trans ?_
  rw [tally,←sum_range_add_sum_Ico _ (show d ≤ N+d+1 by omega),cut,add_comm,
    sum_Ico_eq_sum_range]
  apply add_le_add_right
  calc
    _ ≤ ∑ j ∈ range (N+d+1-d), x^d*x^j := by
      apply sum_le_sum
      intro j _
      rw [wt,factor,coeff_mk,pow_add]
      split
      · simp
      · simpa using mul_nonneg (pow_nonneg hx d) (pow_nonneg hx j)
    _ ≤ _ := by
      rw [←mul_sum]
      simpa only [mul_one_div] using
        mul_le_mul_of_nonneg_left (geom_upper hx hy (N+d+1-d)) (pow_nonneg hx d)

#print axioms tally_product
#print axioms tally_mul_le
#print axioms factor_stable
#print axioms tally_geom_factor
end
end Rim204
