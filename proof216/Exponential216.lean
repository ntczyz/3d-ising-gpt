import Uniform216
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace AllOrders216
noncomputable section

theorem expBand (x : ℝ) (l : 0≤x) (u : x≤1) :
    ∃ t:ℝ, 0≤t ∧ t≤1 ∧ t*(1+x^3)≤1 ∧ up x≤t ∧
    Real.exp (-2*x^3)≤t ∧ |up x-Real.exp (-2*x^3)|≤4*x^6 := by
  have w := pow_nonneg l 3
  have i : 0<1+x^3 := by positivity
  have j : 0<1+2*x^3 := by positivity
  let t : ℝ := 1/(1+2*x^3)
  have f : up x ≤ t := by
    exact (div_le_div_iff i j).mpr (by linarith only [pow_nonneg l 6])
  have g : Real.exp (-2*x^3)≤t := by
    rw [neg_mul,Real.exp_neg,←one_div]
    exact div_le_div_of_nonneg_left (by norm_num) j
      (by linarith only [Real.add_one_le_exp (2*x^3)])
  have z : 1-2*x^3 ≤ up x := by
    exact (le_div_iff i).mpr (by linarith only [pow_nonneg l 6])
  have y : t≤1-2*x^3+4*x^6 := (div_le_iff j).mpr (by linarith only [pow_nonneg l 9])
  have a := Real.add_one_le_exp (-2*x^3)
  refine ⟨t,le_trans (up_bounds x l u).1 f,(div_le_one j).mpr (by linarith),?_,f,g,?_⟩
  · dsimp only [t]
    rw [div_mul_eq_mul_div,div_le_one j]
    linarith
  · rw [abs_le]
    constructor <;> linarith only [f,g,z,y,a]

theorem powerDiff (x y t z : ℝ) (l : 0≤x) (u : x≤t) (r : 0≤y)
    (p : y≤t) (q : |x-y|≤z) (k : ℕ) :
    |x^k-y^k| ≤ k*z*t^(k-1) := by
  have a := (abs_nonneg _).trans q
  have b := l.trans u
  induction k with
  | zero => simp
  | succ k h =>
    by_cases e : k=0
    · simpa [e] using q
    rw [pow_succ',pow_succ',Nat.succ_sub_one,
      show x*x^k-y*y^k=x*(x^k-y^k)+(x-y)*y^k by ring]
    apply le_trans (abs_add _ _)
    rw [abs_mul,abs_mul,abs_of_nonneg l,abs_of_nonneg (pow_nonneg r _)]
    apply le_trans (add_le_add (mul_le_mul u h (abs_nonneg _) b)
      (mul_le_mul q (pow_le_pow_left r p _) (by positivity) a))
    have c : t*t^(k-1)=t^k := by
      rw [←pow_succ',show k-1+1=k by omega]
    rw [Nat.cast_succ,show t*((k:ℝ)*z*t^(k-1))=(k:ℝ)*z*(t*t^(k-1)) by ring,c]
    exact le_of_eq (by ring)

theorem replaceExp (x d : ℝ) (k : ℕ) (l : 0≤x) (u : x≤1) (h : 0≤d) (c : d ≤ 6*k) :
    (k:ℝ)*|2*d*x^5*(up x)^k-2*d*x^5*Real.exp (-2*k*x^3)|≤48*32^3 := by
  obtain ⟨t,t0,t1,g,s,v,f⟩ := expBand _ l u
  have b := powerDiff _ _ _ _ (up_bounds x l u).1 s (Real.exp_pos _).le v f k
  have r := (decay x t k (k-1) l u t0 t1 g (by omega)).2
  rw [show -2*(k:ℝ)*x^3=(k:ℝ)*(-2*x^3) by ring,Real.exp_nat_mul,←mul_sub,
    abs_mul,abs_of_nonneg (show 0≤2*d*x^5 by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (show 2*d*x^5≤2*(6*k)*x^5 by
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      b (abs_nonneg _) (by positivity)) (Nat.cast_nonneg _))
  have y := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one l u (show 9≤11 by decide))
      (show 0≤(k:ℝ)^3 by positivity)) (pow_nonneg t0 (k-1))
  linarith only [y,r]

theorem leadingErr (x g d A : ℝ) (k : ℕ) (l : 0≤x) (u : x≤1)
    (h : 0≤d) (c : d ≤ 6*k) (a : 1 ≤ A)
    (e : |g-(up x)^k*(1-2*d*x^5)|≤336*A*(k*x^6+(k:ℝ)^2*x^10)*(up x)^((k-9)/2)) :
    (k:ℝ)*|abs (g-(up x)^k)-2*d*x^5*Real.exp (-2*k*x^3)| ≤
      336*A*(32^2+32^3)+48*32^3 := by
  have j := (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)).trans
    (dimerUniform x A k l u (by linarith))
  have w := (up_bounds _ l u).1
  have z := abs_abs_sub_abs_le_abs_sub ((up x)^k-g) (2*d*x^5*(up x)^k)
  rw [abs_of_nonneg (show 0≤2*d*x^5*(up x)^k by positivity),
    abs_sub_comm _ g,show (up x)^k-g-2*d*x^5*(up x)^k =
      -(g-(up x)^k*(1-2*d*x^5)) by ring,abs_neg] at z
  apply le_trans (mul_le_mul_of_nonneg_left
    (abs_sub_le _ (2*d*x^5*(up x)^k) _) (Nat.cast_nonneg _))
  rw [mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_left z (Nat.cast_nonneg _)).trans j)
    (replaceExp _ _ _ l u h c)

#print axioms expBand
#print axioms powerDiff
#print axioms replaceExp
#print axioms leadingErr
end
end AllOrders216
