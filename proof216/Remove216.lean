import Damp216
namespace AllOrders216
open Finset
noncomputable section

theorem twoSteps (t : ℝ) (k c : ℕ) (lo : 0 ≤ t) (hi : t≤1)
    (p : c≤k) (q : k≤c+2) : |t^c-t^k| ≤ 2*(1-t)*t^c := by
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_of_le_one lo hi p))]
  have h := pow_le_pow_of_le_one lo hi q
  rw [pow_add] at h
  linarith only [h,mul_nonneg (pow_nonneg lo c) (sq_nonneg (1-t))]

theorem remove_site (x A : ℝ) (k c : ℕ) (g u : ℝ) (l : 0≤x) (r : x≤1)
    (a : 1≤A) (p : c≤k) (q : k≤c+2)
    (e : |g-(up x)^c|≤(c:ℝ)*(2*A*x^5)*(up x)^((c-7)/2))
    (e' : |u-minFault x*g|≤A*x^5*(up x)^((c-6)/2)) :
    |u-x^3*(up x)^k| ≤(6*A*x^5+2*A*k*x^8)*(up x)^((k-9)/2) := by
  obtain ⟨t,t1,_,te⟩ := up_bounds _ l r
  obtain ⟨z,d,_,j⟩ := minFault_bound _ l r
  let D := (up x)^((k-9)/2)
  have d0 : 0≤D := pow_nonneg t _
  have h : (up x)^c ≤ D := pow_le_pow_of_le_one t t1 (by omega)
  have r1 := e'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one t t1
    (show (k-9)/2 ≤ (c-6)/2 by omega)) (by positivity))
  have r2 : |minFault x*g-minFault x*(up x)^c|≤x^3*(k*(2*A*x^5)*D) := by
    rw [←mul_sub,abs_mul,abs_of_nonneg z]
    apply mul_le_mul d _ (abs_nonneg _) (pow_nonneg l 3)
    exact e.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (show (c:ℝ)≤k by exact_mod_cast p) (by positivity))
      (pow_le_pow_of_le_one t t1 (by omega)) (by positivity) (by positivity))
  have r3 : |minFault x*(up x)^c-x^3*(up x)^c|≤x^6*D := by
    rw [←sub_mul,abs_mul,abs_of_nonneg (pow_nonneg t _)]
    exact mul_le_mul j h (by positivity) (by positivity)
  have r4 : |x^3*(up x)^c-x^3*(up x)^k|≤x^3*(4*x^3*D) := by
    rw [←mul_sub,abs_mul,abs_of_nonneg (pow_nonneg l _)]
    have b := twoSteps _ _ _ t t1 p q
    rw [te] at b
    exact mul_le_mul_of_nonneg_left (b.trans
      (mul_le_mul (by linarith) h (by positivity) (by positivity))) (by positivity)
  have f : x^6*D≤A*x^5*D := mul_le_mul_of_nonneg_right
    ((pow_le_pow_of_le_one l r (show 5≤6 by decide)).trans
      (le_mul_of_one_le_left (by positivity) a)) d0
  apply le_trans (abs_sub_le _ (minFault x*g) _)
  have i := abs_sub_le (minFault x*g) (minFault x*(up x)^c) (x^3*(up x)^k)
  have m := abs_sub_le (minFault x*(up x)^c) (x^3*(up x)^c) (x^3*(up x)^k)
  change _ ≤ (6*A*x^5+2*A*k*x^8)*D
  change _ ≤ A*x^5*D at r1
  linarith only [r1,r2,r3,r4,i,m,f]

theorem exact_perimeter {V : Type*} [DecidableEq V] (A T : Finset V)
    (s : V→ℝ) (t : ∀ i∈T,s i=if i∈A then -1 else 1) (c : T.card=6) :
    ∑i∈T,s i=6-2*((T∩A).card:ℝ) := by
  have e : ∀ i∈T, s i = 1-2*(if i∈A then (1:ℝ) else 0) := by
    intro i hi
    rw [t _ hi]
    split <;> norm_num
  rw [sum_congr rfl e,sum_sub_distrib,sum_const,nsmul_eq_mul,c,←mul_sum,
    sum_boole,filter_mem_eq_inter]
  norm_num

#print axioms twoSteps
#print axioms remove_site
#print axioms exact_perimeter
end
end AllOrders216
