import Remove216
import Fault216
namespace AllOrders216
open Finset
noncomputable section

def corrected (x : ℝ) (k : ℕ) (g d : ℝ) := g+2*d*x^5*(up x)^k

theorem step (x A : ℝ) (k : ℕ) (g h d b : ℝ) (s u : Fin 6→ℝ)
    (p : 0≤x) (v : x≤1) (a : 1≤A) (e : d-b=∑ i,s i) (m : ∀ i,|s i|≤1)
    (q : |g-up x*h+2*x^2*∑ i,s i*u i| ≤234*A*x^6*(up x)^((k+1-9)/2))
    (r : ∀ i, |u i-x^3*(up x)^(k+1)| ≤
      (6*A*x^5+2*A*(k+1:ℕ)*x^8)*(up x)^((k+1-9)/2)) :
    |corrected x (k+1) g d-up x*corrected x k h b| ≤
      336*A*(x^6+(k+1:ℕ)*x^10)*(up x)^((k+1-9)/2) := by
  have y : 0≤A := by linarith
  have n := (up_bounds _ p v).1
  let D := (up x)^((k+1-9)/2)
  let B := (6*A*x^5+2*A*(k+1:ℕ)*x^8)*D
  have sumerr : |∑i,s i*(u i-x^3*(up x)^(k+1))| ≤ 6*B := by
    apply le_trans (abs_sum_le_sum_abs _ _)
    calc
      _ ≤ ∑ _i:Fin 6,B := by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (m i)).trans (r i)
      _ = _ := by simp [nsmul_eq_mul]
  have val : corrected x (k+1) g d-up x*corrected x k h b =
      (g-up x*h+2*x^2*∑i,s i*u i) -
      2*x^2*(∑i,s i*(u i-x^3*(up x)^(k+1))) := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,←e,corrected,pow_succ (up x) k]
    ring
  rw [val]
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_of_nonneg (show 0≤2*x^2 by positivity)]
  apply le_trans (add_le_add q
    (mul_le_mul_of_nonneg_left sumerr (show 0≤2*x^2 by positivity)))
  have z : 0≤D := by dsimp only [D];positivity
  have lo := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p v (show 6≤7 by decide)) y) z
  have i : 0≤A*x^6*D := by positivity
  have j : 0≤A*(k+1:ℕ)*x^10*D := by positivity
  dsimp only [B]
  change 234*A*x^6*D+_ ≤ 336*A*(x^6+(k+1:ℕ)*x^10)*D
  linarith only [lo,i,j]

theorem expand (x A : ℝ) (k : ℕ) (G D : ℕ→ℝ)
    (p : 0≤x) (v : x≤1) (a : 1≤A) (z : G 0=1) (b : D 0=0)
    (c : ∀ i<k, |corrected x (i+1) (G (i+1)) (D (i+1))-up x*corrected x i (G i) (D i)| ≤
      336*A*(x^6+(i+1:ℕ)*x^10)*(up x)^((i+1-9)/2)) :
    |G k-(up x)^k*(1-2*D k*x^5)|≤336*A*(k*x^6+(k:ℝ)^2*x^10)*(up x)^((k-9)/2) := by
  obtain ⟨n,h,_,_⟩ := up_bounds _ p v
  have s := product_replace (up x) k 9 (fun i => corrected x i (G i) (D i))
    (by simp [corrected,z,b]) n h (336*A*(x^6+k*x^10)) (by positivity)
  have j : |corrected x k (G k) (D k)-(up x)^k| ≤
      k*(336*A*(x^6+k*x^10))*(up x)^((k-9)/2) := by
    apply s
    intro i hi
    apply le_trans (c i hi)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add_left
    exact mul_le_mul_of_nonneg_right
      (show ((i+1:ℕ):ℝ)≤k by exact_mod_cast (show i+1≤k by omega)) (by positivity)
  unfold corrected at j
  convert j using 1
  · congr 1;ring
  · ring

#print axioms step
#print axioms expand
end
end AllOrders216
