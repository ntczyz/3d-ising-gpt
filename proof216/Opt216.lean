import Exponential216
namespace AllOrders216
noncomputable section

theorem cubicOpt (s : ℝ) (h : 0≤s) :
    s^5*Real.exp (-6*s)≤(5/6:ℝ)^5*Real.exp (-5) := by
  have p : s ≤ 5/6*Real.exp (6*s/5-1) :=
    by linarith only [Real.add_one_le_exp (6*s/5-1)]
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left h p 5)
    (Real.exp_pos (-6*s)).le)
  rw [mul_pow,←Real.exp_nat_mul,mul_assoc,←Real.exp_add,
    show (↑(5:ℕ):ℝ)*(6*s/5-1) + -6*s=-5 by norm_num;ring]

theorem cube_identity (k x : ℝ) :
    k^2*(2*(6*k)*x^5*Real.exp (-2*k*x^3))^3 =
      12^3*((k*x^3)^5*Real.exp (-6*(k*x^3))) := by
  rw [mul_pow _ (Real.exp _),←Real.exp_nat_mul,
    show (↑(3:ℕ):ℝ)*(-2*k*x^3)=-6*(k*x^3) by norm_num;ring]
  ring

theorem optimum (k d x : ℝ) (a : 0≤k) (l : 0≤x) (p : 0≤d) (c : d≤6*k) :
    k^2*(2*d*x^5*Real.exp (-2*k*x^3))^3≤12^3*(5/6:ℝ)^5*Real.exp (-5) := by
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c
      (by norm_num : (0:ℝ)≤2)) (pow_nonneg l 5)) (Real.exp_pos (-2*k*x^3)).le
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left (by positivity) h 3)
    (sq_nonneg _))
  rw [cube_identity,mul_assoc (12^3:ℝ) ((5/6)^5)]
  exact mul_le_mul_of_nonneg_left (cubicOpt _ (by positivity)) (by norm_num)

theorem attained (k x : ℝ) (h : k*x^3=5/6) :
    k^2*(2*(6*k)*x^5*Real.exp (-2*k*x^3))^3=12^3*(5/6:ℝ)^5*Real.exp (-5) := by
  rw [cube_identity,h,show -6*(5/6:ℝ)=-5 by norm_num,mul_assoc (12^3:ℝ) ((5/6)^5)]

#print axioms cubicOpt
#print axioms cube_identity
#print axioms optimum
#print axioms attained
end
end AllOrders216
