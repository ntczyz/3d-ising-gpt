import Cost225
set_option autoImplicit false
namespace Certificate225
open Real
noncomputable section

def radial (k : ℕ) : ℝ := 1-k/(2:ℝ)^k

theorem stableEnd (k : ℕ) (p : 2≤k) : 0<radial k ∧ radial k<1 := by
  have q (i : ℕ) : (i:ℝ)+1 ≤ (2:ℝ)^i := by
    induction i with
    | zero => simp
    | succ i h =>
      rw [Nat.cast_succ,pow_succ]
      linarith only [h,show 0<(2:ℝ)^i by positivity, Nat.cast_nonneg (α:=ℝ) i]
  have a : 0<k := by omega
  unfold radial
  constructor
  · exact sub_pos.mpr ((div_lt_iff (by positivity)).mpr (by linarith only [q k]))
  · exact sub_lt_self _ (div_pos (Nat.cast_pos.mpr a) (by positivity))

theorem priceStep (k : ℕ) (p : 2≤k) : radial k≤radial (k+1) := by
  have a : (2:ℝ)≤k := by exact_mod_cast p
  rw [radial,radial,Nat.cast_succ,pow_succ]
  apply sub_le_sub_left
  rw [div_le_div_iff (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (show (1:ℝ)≤k by linarith only [a])
    (show 0≤(2:ℝ)^k by positivity)]

theorem shrink (k : ℕ) (p : 2≤k) :
    (radial k)^(2^k : ℕ) ≤ (1/2:ℝ)^k := by
  have j : radial k≤exp (-(k:ℝ)/(2:ℝ)^k) := by
    unfold radial
    rw [neg_div]
    linarith only [add_one_le_exp (-((k:ℝ)/(2:ℝ)^k))]
  have x : exp (-1) ≤ (1/2:ℝ) := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 1])
  apply le_trans (pow_le_pow_left (stableEnd k p).1.le j _)
  apply le_trans _ (pow_le_pow_left (exp_pos (-1)).le x k)
  rw [←exp_nat_mul,←exp_nat_mul]
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  have a : (2:ℝ)^k*( -(k:ℝ)/2^k) = (k:ℝ)*(-1) := by
    rw [mul_div_cancel₀ _ (by positivity)]
    ring
  exact (congrArg exp a).le

#print axioms stableEnd
#print axioms priceStep
#print axioms shrink
end
end Certificate225
