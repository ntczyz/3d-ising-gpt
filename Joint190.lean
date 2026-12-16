import Marks190
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Sum all radial orders and all excess classes with a second activity.
The walk count and the old multivariate norm are explicit hypotheses. -/
namespace Joint190
open Finset
open scoped BigOperators
noncomputable section

def bound (D : ℕ → ℕ → ℝ) (n : ℕ) :=
  ∀ k h : ℕ, h<k → |D (k-h) h| ≤
    2^n*((h:ℝ)+1)*((2*k+1).choose h:ℝ)*(n:ℝ)^(2*k+1)*16^h

def slice (D : ℕ → ℕ → ℝ) (t z : ℝ) (k : ℕ) :=
  ∑ h ∈ range k, |D (k-h) h| * t^(2*k+1)*z^h

theorem positive (D : ℕ → ℕ → ℝ) {t z : ℝ} (ht : 0≤t) (hz : 0≤z)
    (k : ℕ) : 0 ≤ slice D t z k :=
  sum_nonneg (fun _ _ => by positivity)

theorem sum_bound {D : ℕ → ℕ → ℝ} {n : ℕ} (b : bound D n) {t z : ℝ}
    (ht : 0≤t) (hz : 0≤z) (k : ℕ) :
    slice D t z k ≤ 2^n*((k:ℝ)+1)*((n:ℝ)*t*(1+16*z))^(2*k+1) := by
  have q : (∑ h ∈ range k, (16*z)^h*((2*k+1).choose h:ℝ)) ≤ (1+16*z)^(2*k+1) := by
    rw [add_comm (1:ℝ),add_pow]
    simp only [one_pow,mul_one]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by positivity)
  rw [mul_pow ((n:ℝ)*t),←mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left q (by positivity :
     0 ≤ (2:ℝ)^n*((k:ℝ)+1)*((n:ℝ)*t)^(2*k+1)))
  rw [slice,mul_sum]
  apply sum_le_sum
  intro h hh
  have u := mem_range.mp hh
  have v : (h:ℝ)+1 ≤ (k:ℝ)+1 := add_le_add_right (Nat.cast_le.mpr u.le) _
  have g := b k h u
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right g
        (pow_nonneg ht (2*k+1))) (pow_nonneg hz h))
  calc
    _ = ((2:ℝ)^n*((n:ℝ)*t)^(2*k+1)*((16*z)^h*((2*k+1).choose h:ℝ)))*((h:ℝ)+1) := by
      rw [mul_pow (n:ℝ),mul_pow 16]; ring
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_left v (by positivity :
        0 ≤ (2:ℝ)^n*((n:ℝ)*t)^(2*k+1)*((16*z)^h*((2*k+1).choose h:ℝ))))
      exact le_of_eq (by ring)

theorem geometric {a : ℝ} (p : 0≤a) (q : a<1) :
    Summable (fun k : ℕ => ((k:ℝ)+1)*a^k) := by
  have eq (m : ℕ) : (∑ k ∈ range m, ((k:ℝ)+1)*a^k)*(1-a)^2+
      a^m*((m:ℝ)*(1-a)+1)=1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,Nat.cast_succ,pow_succ a m]
      linear_combination ih
  have u : 0<1-a := by linarith
  apply summable_of_sum_range_le (c:=1/(1-a)^2) (fun _ => by positivity)
  intro m
  rw [le_div_iff (by positivity)]
  linarith only [eq m, show 0 ≤ a^m*((m:ℝ)*(1-a)+1) by positivity]

theorem converges {D : ℕ → ℕ → ℝ} {n : ℕ} (b : bound D n) {t z : ℝ}
    (ht : 0≤t) (hz : 0≤z) (small : (n:ℝ)*t*(1+16*z)<1) :
    Summable (slice D t z) := by
  let a := (n:ℝ)*t*(1+16*z)
  have p : 0≤a := by dsimp [a]; positivity
  have q : a<1:=small
  have y : a^2<1 := by nlinarith
  have s := (geometric (sq_nonneg a) y).mul_left ((2:ℝ)^n*a)
  apply Summable.of_nonneg_of_le (positive D ht hz) _ s
  intro k
  apply le_trans (sum_bound b ht hz k)
  change 2^n*((k:ℝ)+1)*a^(2*k+1)≤2^n*a*(((k:ℝ)+1)*(a^2)^k)
  rw [pow_succ,pow_mul]; exact le_of_eq (by ring)

theorem interpolate (D : ℕ → ℕ → ℝ) {R T x z : ℝ}
    (r : 0≤R) (t : 0≤T) (a : 0≤x) (b : 0≤z) (e : x^3=R^2*T)
    (s : Summable (slice D R 1)) (u : Summable (slice D T (z^3))) :
    Summable (slice D x z) := by
  apply Summable.of_nonneg_of_le (positive D a b) _ (s.add u)
  intro k
  rw [slice,slice,slice,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [one_pow,mul_one]
  exact Marks190.weights _ _ _ _ _ (abs_nonneg _) r t b e _ _

theorem near (D : ℕ → ℕ → ℝ) (b : bound D 3)
    (multivariate : Summable (slice D (594/3125) 1)) :
    Summable (slice D (109/500) (43/200)) := by
  apply interpolate (T:=6475145/22581504) D (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) Marks190.sample.1 multivariate
  exact converges b (by norm_num) (by norm_num) (by norm_num)

#print axioms positive
#print axioms sum_bound
#print axioms geometric
#print axioms converges
#print axioms interpolate
#print axioms near
end
end Joint190
