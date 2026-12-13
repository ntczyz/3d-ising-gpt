import Corner180Local
open Finset Real
namespace Shell183
noncomputable section

theorem renewal (b f : ℝ) (hb : 0 < b) (h : b = 1 + f*b) :
    1-f = 1/b := by
  rw [eq_div_iff hb.ne']
  linarith

theorem gaps {ι : Type} (s : Finset ι) (f g w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hc : ∀ i ∈ s, f i ≤ 2*g i ∧ g i ≤ 4*f i) :
    (∑ i ∈ s, f i*w i) ≤ 2*(∑ i ∈ s, g i*w i) ∧
    (∑ i ∈ s, g i*w i) ≤ 4*(∑ i ∈ s, f i*w i) := by
  rw [mul_sum, mul_sum]
  constructor
  · apply sum_le_sum
    intro i hi
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc i hi).1 (hw i hi)
  · apply sum_le_sum
    intro i hi
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc i hi).2 (hw i hi)

/-- Remove the coincident one-step paths before comparing unordered pairs. -/
theorem gap_bound (B u v c C n : ℝ) (hB : 0 < B) (hn : 0 < n)
    (hl : c*n ≤ B) (hu : B ≤ C*n) (hc : 0 < c) (hC : 0 < C)
    (hs : 0 ≤ u) (small : C*n*u ≤ 1)
    (lo : 1/B - u/3 ≤ 2*v) (hi : v ≤ 4*(1/B-u/3)) :
    1/(3*C) ≤ n*v ∧ n*v ≤ 4/c := by
  have hb : 0 < 1/B := by positivity
  have p := mul_le_mul_of_nonneg_right hu hb.le
  have q := mul_le_mul_of_nonneg_right hl hb.le
  have id : B*(1/B) = 1 := by rw [mul_one_div, div_self hB.ne']
  rw [id] at p q
  have r := mul_le_mul_of_nonneg_left lo (mul_pos hC hn).le
  have t := mul_le_mul_of_nonneg_left hi (mul_pos hc hn).le
  constructor
  · rw [div_le_iff (by positivity)]
    linarith
  · rw [le_div_iff hc]
    linarith [mul_nonneg (mul_pos hc hn).le hs]

/-- At u = exp (-(k+1)*y), a lower bound c/y on v makes v^k/u unbounded. -/
theorem scale (k : ℕ) (y v c : ℝ) (hy : 0 < y) (hc : 0 < c) (hv : c ≤ y*v) :
    y*c^k ≤ exp (((k+1 : ℕ) : ℝ)*y) * v^k := by
  have hv' : 0 < v := pos_of_mul_pos_right (hc.trans_le hv) hy.le
  have p : y ≤ exp y := by linarith [Real.add_one_le_exp y]
  calc
    _ ≤ y*(y*v)^k := mul_le_mul_of_nonneg_left (pow_le_pow_left hc.le hv k) hy.le
    _ = y^(k+1)*v^k := by rw [mul_pow, pow_succ]; ring
    _ ≤ (exp y)^(k+1)*v^k := mul_le_mul_of_nonneg_right
      (pow_le_pow_left hy.le p _) (pow_nonneg hv'.le k)
    _ = _ := by rw [Real.exp_nat_mul]

theorem escape (k : ℕ) (y v c M : ℝ) (hy : 0 < y) (hc : 0 < c) (hv : c ≤ y*v)
    (bound : v^k ≤ M * exp (-(((k+1 : ℕ) : ℝ)*y))) :
    y*c^k ≤ M := by
  refine (scale k y v c hy hc hv).trans ?_
  refine (mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le).trans_eq ?_
  rw [Real.exp_neg, mul_left_comm, mul_inv_cancel (Real.exp_pos _).ne', mul_one]

end
#print axioms renewal
#print axioms gaps
#print axioms gap_bound
#print axioms scale
#print axioms escape
end Shell183
