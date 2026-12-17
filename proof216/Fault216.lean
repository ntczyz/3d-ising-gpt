import Damp216
namespace AllOrders216
open Finset
noncomputable section

theorem local_cost (x p : ℝ) (n : ℕ) (w : 0≤x) (v : x≤1) (l : 0≤p) (h : p≤1)
    (b : n≤6) (z : n=0 → p=minFault x) (o : n=1→p=x^2/(1+x^2)) :
    |2*(p-minFault x)-2*x^2*(n:ℝ)| ≤ 4*x^3*n+14*((n:ℝ)*((n:ℝ)-1)/2) := by
  obtain ⟨u,j,_,_⟩ := minFault_bound x w v
  by_cases n0 : n = 0
  · simp [n0,z n0]
  by_cases n1 : n = 1
  · have a : p≤x^2 := (o n1).le.trans (div_le_self (sq_nonneg _) (by nlinarith))
    have c : x^2-x^4 ≤ p := by
      rw [o n1,le_div_iff (by positivity)]
      linarith only [pow_nonneg w 6]
    have e := pow_le_pow_of_le_one w v (show 3≤4 by norm_num)
    rw [n1,Nat.cast_one,abs_le]
    constructor <;> linarith [pow_nonneg w 3]
  have t : (2:ℝ)≤n := by exact_mod_cast (show 2≤n by omega)
  have s : (n:ℝ)≤6 := by exact_mod_cast b
  have a := mul_le_mul (pow_le_one 2 w v) s (by linarith) (by norm_num)
  have c : 1≤(n:ℝ)*((n:ℝ)-1)/2 := by nlinarith
  have f : 0≤ x^3*(n:ℝ) := by positivity
  have g : 0≤ x^2*(n:ℝ) := by positivity
  rw [abs_le]
  constructor <;> linarith [pow_le_one 3 w v]

theorem avg_local {I : Type*} (E : Finset I) (w p : I→ℝ) (n : I→ℕ)
    (x A : ℝ) (h : ∀ i∈E,0≤w i)
    (B : (∑ i∈E,w i*n i) ≤ 6*A*x^3)
    (pair : (∑ i∈E,w i*((n i:ℝ)*((n i:ℝ)-1)/2)) ≤15*A*x^6)
    (a : 0≤x) (v : x≤1)
    (c : ∀ i∈E,0≤p i ∧ p i≤1 ∧ n i≤6 ∧ (n i=0 → p i=minFault x) ∧
      (n i=1 → p i=x^2/(1+x^2))) :
    (∑ i∈E,w i* |2*(p i-minFault x)-2*x^2*(n i:ℝ)|) ≤ 234*A*x^6 := by
  calc
    _ ≤ ∑ i∈E,(4*x^3*(w i*n i)+14*(w i*((n i:ℝ)*((n i:ℝ)-1)/2))) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨e,f,g,j,k⟩ := c i hi
      apply le_trans (mul_le_mul_of_nonneg_left
        (local_cost x (p i) (n i) a v e f g j k) (h i hi))
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      linarith only [pair,mul_le_mul_of_nonneg_left B (pow_nonneg a 3)]

#print axioms local_cost
#print axioms avg_local
end
end AllOrders216
