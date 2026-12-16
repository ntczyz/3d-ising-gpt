import Tally204

/- Truncations of the four-corner generating function. An offset j
   (with either sign) costs j^2. Every possible part size has four
   independent unrestricted multiplicities. -/
namespace Rim204
open Real PowerSeries Finset
open scoped BigOperators Classical
noncomputable section

def theta : Counts := PowerSeries.mk fun k =>
  if k = 0 then 1 else if ∃ j : ℕ, j^2=k then 2 else 0

def addColors (d : ℕ) (p : Counts) : ℕ → Counts
  | 0 => p
  | t+1 => factor d * addColors d p t

def corners : ℕ → Counts
  | 0 => theta
  | m+1 => addColors (m+1) (corners m) 4

def deficit (k : ℕ) : ℕ := coeff ℕ k (corners k)

lemma colors_stable (p : Counts) {n d : ℕ} (h : n < d) (t : ℕ) :
    coeff ℕ n (addColors d p t) = coeff ℕ n p := by
  induction t with
  | zero => rfl
  | succ t ih => rw [addColors,factor_stable _ h,ih]

theorem stable_deficit {n m : ℕ} (h : n ≤ m) : coeff ℕ n (corners m) = deficit n := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    rw [corners,colors_stable _ (show n < m+1 by omega),ih]

lemma full_partial (N : ℕ) (x : ℝ) :
    ∑ i ∈ range (N+1), (deficit i:ℝ)*x^i = tally (corners N) x N := by
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [wt,stable_deficit (by omega : i ≤ N)]

variable {x : ℝ}

lemma theta_upper (hx : 0 ≤ x) (hy : x < 1) (N : ℕ) :
    tally theta x N ≤ 2/(1-x) := by
  calc
    _ ≤ ∑ j ∈ range (N+1), 2*x^j := by
      apply sum_le_sum
      intro i _
      rw [wt,theta,coeff_mk]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx _)
      split_ifs <;> norm_num
    _ ≤ _ := by
      rw [←mul_sum]
      convert mul_le_mul_of_nonneg_left (geom_upper hx hy (N+1)) (by norm_num : (0:ℝ) ≤ 2)
        using 1
      ring

lemma colors_upper (d : ℕ) (hd : 0 < d) (p : Counts) (t : ℕ)
    (hx : 0 ≤ x) (hy : x < 1) (N : ℕ) :
    tally (addColors d p t) x N ≤ exp ((t:ℝ)*(x^d/(1-x))) * tally p x N := by
  induction t with
  | zero => simp [addColors]
  | succ t ih =>
    rw [addColors,Nat.cast_succ,add_mul,one_mul,exp_add, mul_comm (exp ((t:ℝ)*_)),
      mul_assoc]
    exact (tally_mul_le _ _ hx N).trans (mul_le_mul
      (tally_geom_factor d hd hx hy N) ih (tally_nonneg _ hx N) (exp_pos _).le)

lemma corners_upper (hx : 0 ≤ x) (hy : x < 1) (M N : ℕ) :
    tally (corners M) x N ≤ 2/(1-x) *
      exp (∑ i ∈ range M, 4*(x^(i+1)/(1-x))) := by
  induction M with
  | zero => simpa only [corners,range_zero,sum_empty,exp_zero,mul_one] using theta_upper hx hy N
  | succ m ih =>
    rw [corners]
    refine (colors_upper (m+1) (by omega) (corners m) 4 hx hy N).trans ?_
    rw [sum_range_succ,exp_add,←mul_assoc,mul_comm _ (exp (4*_))]
    push_cast
    exact mul_le_mul_of_nonneg_left ih (exp_pos _).le

lemma shift_upper (hx : 0 ≤ x) (hy : x < 1) (M : ℕ) :
    (∑ i ∈ range M, 4*(x^(i+1)/(1-x))) ≤ 4/(1-x)^2 := by
  have pos := sub_pos.mpr hy
  have h : ∑ i ∈ range M, x^(i+1) ≤ 1/(1-x) := by
    refine le_trans ?_ (geom_upper hx hy M)
    apply sum_le_sum
    intro i _
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hx _) hy.le
  rw [←mul_sum,←sum_div]
  convert mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h pos.le)
    (by norm_num : (0:ℝ) ≤ 4) using 1
  simp only [div_eq_mul_inv,← inv_pow]
  ring

theorem partial_upper (x : ℝ) (hx : 0 ≤ x) (hy : x < 1) (N : ℕ) :
    ∑ i ∈ range (N+1), (deficit i:ℝ)*x^i ≤ 2/(1-x) * exp (4/(1-x)^2) := by
  rw [full_partial]
  exact (corners_upper hx hy N N).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (shift_upper hx hy N)) (div_nonneg (by norm_num) (sub_pos.mpr hy).le))

#print axioms stable_deficit
#print axioms full_partial
#print axioms corners_upper
#print axioms partial_upper
end
end Rim204
