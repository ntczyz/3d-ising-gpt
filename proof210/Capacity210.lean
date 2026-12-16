import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Contact210
open Finset
open scoped BigOperators

theorem radius :
    let r : ℝ := 1/20
    let u := r^2
    let q := (1-u)*(1-6*u-u^2)*(1-14*u-u^2)
    0 < q ∧
    r*(1+16*u+46*u^2+16*u^3+u^4)/q ≤ 3/50 ∧
    2*r^3/((1-u)*(1-14*u-u^2)) ≤ 1/3600 ∧
    16*r^5/q ≤ 1/180000 := by
  intro r u q
  have h : (9:ℝ)/10 ≤ q := by norm_num [q,u,r]
  have hp : 0 < q := lt_of_lt_of_le (by norm_num) h
  refine ⟨hp, (div_le_iff hp).mpr ?_, ?_, (div_le_iff hp).mpr ?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3/50))
    norm_num [u,r]
  · norm_num [u,r]
  · apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 1/180000))
    norm_num [r]

theorem radius_row :
    let a : ℝ := 3/50
    let b : ℝ := 1/3600
    let c : ℝ := 1/180000
    let u := 4*20*b+16*6*c
    6*a<1 ∧ (1/4+2*(u+(6*a+u)^2))/(1-6*a) ≤ 1 := by
  norm_num

variable {X I : Type} (children : X → Finset I) (next : X → I → X)
    (cost : X → I → ℝ) (pay : X → ℝ)

noncomputable def harvest : ℕ → X → ℝ
  | 0,x => pay x
  | n+1,x => pay x + ∑ i ∈ children x, cost x i * harvest n (next x i)

theorem tree_cap (V : X → ℝ) (base : ∀ x, pay x ≤ V x)
    (nn : ∀ x i, i ∈ children x → 0 ≤ cost x i)
    (step : ∀ x, pay x + ∑ i ∈ children x, cost x i * V (next x i) ≤ V x)
    (n : ℕ) (x : X) : harvest children next cost pay n x ≤ V x := by
  induction n generalizing x with
  | zero => exact base x
  | succ n ih =>
    rw [harvest]
    exact le_trans (add_le_add_left (sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_left (ih (next x i)) (nn x i hi))) _) (step x)

theorem weighted_tail (f : ℕ → ℝ) (s : Finset ℕ) (m r : ℕ)
    (nn : ∀ i ∈ s, 0 ≤ f i) (lo : ∀ i ∈ s, r ≤ i)
    (cap : ∑ i ∈ s, (2:ℝ)^i * f i ≤ 4^m) :
    (∑ i ∈ s, f i) ≤ 4^m / (2:ℝ)^r := by
  apply (le_div_iff (by positivity : (0:ℝ) < 2^r)).mpr
  rw [mul_comm,mul_sum]
  apply le_trans _ cap
  exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right
    (pow_le_pow_right (by norm_num : (1:ℝ)≤2) (lo i hi)) (nn i hi))

#print axioms radius
#print axioms radius_row
#print axioms tree_cap
#print axioms weighted_tail
end Contact210
