import Damp216
namespace AllOrders216
open Finset
noncomputable section

theorem countPair (a b c : ℕ) (l : 1 ≤ a) (m : 1 ≤ b) (n : 1≤c)
    (i : 2≤a ∨ 2≤b) (j : 2≤a ∨ 2≤c) (k : 2≤b ∨ 2≤c) :
    10 ≤ 2*(a+b+c) := by omega

theorem threeFloor (a b c : ℕ) (l : 1 ≤ a) (m : 1≤b) (n : 1≤c)
    (i : a=1 → 3≤b ∧ 3≤c) (j : b=1 → 3≤a ∧ 3≤c)
    (k : c=1 → 3≤a ∧ 3≤b) (f : 3≤a ∨ 3≤b ∨ 3≤c) :
    14≤2*(a+b+c) := by omega

theorem cut_count (m : ℕ) (_hm : 1≤m) : (m:ℝ)*12^(2*m-2)≤(288:ℝ)^m := by
  have p : (m:ℝ)≤2^m := by
    exact_mod_cast (Nat.lt_two_pow m).le
  have b : (12:ℝ)^(2*m-2)≤12^(2*m) := by
    have e := mul_le_mul_of_nonneg_left
      (one_le_pow_of_one_le (show (1:ℝ)≤12 by norm_num) 2)
      (show 0≤(12:ℝ)^(2*m-2) by positivity)
    rwa [mul_one,←pow_add,show 2*m-2+2=2*m by omega] at e
  calc
    _ ≤ (2:ℝ)^m*12^(2*m) := mul_le_mul p b (by positivity) (by positivity)
    _ = _ := by rw [pow_mul,←mul_pow]; norm_num

theorem half_geom (n : ℕ) (x : ℝ) (p : 0≤x) (q : x≤1/2) : (∑ j∈range n,x^j)≤2 := by
  have c : (∑ j∈range n,x^j)+2*x^n ≤ 2 := by
    induction n with
    | zero => simp
    | succ n i =>
      rw [sum_range_succ,pow_succ]
      linarith only [i,mul_le_mul_of_nonneg_left q (pow_nonneg p n)]
  linarith only [c,pow_nonneg p n]

theorem contour_tail (d n : ℕ) (v p : ℝ) (b : 1 ≤ d) (l : 0 ≤ v) (h : p ≤ 1)
    (e : p ≤ ∑ j∈range n,((d+j:ℕ):ℝ)*12^(2*(d+j)-2)*v^(d+j)) :
    p ≤ (576*v)^d := by
  by_cases t : 1≤576*v
  · exact h.trans (one_le_pow_of_one_le t _)
  have u : 0 ≤ 288*v := by positivity
  calc
    _ ≤ (288*v)^d * (∑ j∈range n,(288*v)^j) := by
      apply le_trans e
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      rw [←pow_add,mul_pow]
      exact mul_le_mul_of_nonneg_right (cut_count _ (by omega)) (by positivity)
    _ ≤ (288*v)^d * (2:ℝ)^d := mul_le_mul_of_nonneg_left
      ((half_geom _ _ u (by linarith)).trans
       (by
          have f := mul_le_mul_of_nonneg_left
            (one_le_pow_of_one_le (show (1:ℝ)≤2 by norm_num) (d-1))
            (show 0≤(2:ℝ)^1 by norm_num)
          rwa [mul_one,←pow_add,show 1+(d-1)=d by omega,pow_one] at f))
      (pow_nonneg u _)
    _ = _ := by rw [←mul_pow];congr 1;ring

theorem facts (x a b c A : ℝ) (l : 0≤x) (u : x≤1) (h : 1≤A)
    (_s : 0≤a) (q : a ≤ minFault x+b) (b1 : b≤A*x^5) (c1 : c≤A*x^7)
    (p : ℝ) (e : p ≤ (x^3+6*x^5)*a+c) :
    a≤(A+1)*x^3 ∧ a-minFault x≤A*x^5 ∧ p ≤(8*A+7)*x^6 := by
  have z := (minFault_bound _ l u).2.1
  have o : 0≤A := by linarith
  have s := pow_le_pow_of_le_one l u (show 3≤5 by decide)
  have d : a≤(A+1)*x^3 := by linarith only [z,q,b1,mul_le_mul_of_nonneg_left s o]
  refine ⟨d,by linarith,?_⟩
  have f := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one l u (show 6≤7 by decide)) o
  have g := mul_le_mul (show x^3+6*x^5≤7*x^3 by linarith) d _s (by positivity)
  linarith only [e,g,f,c1]

#print axioms countPair
#print axioms threeFloor
#print axioms cut_count
#print axioms half_geom
#print axioms contour_tail
#print axioms facts
end
end AllOrders216
