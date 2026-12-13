import Shell187Gram
namespace Jet187
open Finset
open scoped BigOperators
noncomputable section

variable {R : Type*} [CommRing R]

/-- Multiplication by the new kernel denominator annihilates
    all the previously matched monomials. -/
theorem annihilate_one (q : R) (l : ℕ) :
    q^(l+1)-q*q^l = 0 := by ring

theorem annihilate_two (p q : R) (l : ℕ) :
    p^(l+2)-(p+q)*p^(l+1)+p*q*p^l = 0 := by ring

theorem pick_one (p q : R) (l : ℕ) :
    p^(l+1)-q*p^l = (p-q)*p^l ∧ q^(l+1)-q*q^l = 0 := by
  constructor <;> ring

theorem response {F : Type*} [Field F] (N : ℕ) (z u : F) (hz : z ≠ 0)
    (s : Finset ℕ) (h : ∀ i ∈ s, i ≤ N) (c : ℕ → F) :
    (∑ i ∈ s, c i * u^i * (z*u)^(N-i)) =
      (z*u)^N * ∑ i ∈ s, c i * (z⁻¹)^i := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have hz' : z^i ≠ 0 := pow_ne_zero _ hz
  rw [inv_pow,mul_pow,mul_pow]
  conv => rhs; rw [← Nat.add_sub_of_le (h i hi),pow_add,pow_add]
  field_simp
  ring

theorem mixed_pick (p q A B : R) (l : ℕ) :
    (A*p^(l+1)+B*q^(l+1))-q*(A*p^l+B*q^l) = A*(p-q)*p^l := by ring

theorem geometric_budget (N : ℕ) :
    (∑ i ∈ range N, (1/2:ℝ)^i/4) + (1/2:ℝ)^N/2 = 1/2 := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    linarith

theorem reserve (d : ℕ → ℝ) (bound : ∀ n, |d n| ≤ (1/2:ℝ)^n/4) (N : ℕ) :
    1/2 ≤ 1+∑ n ∈ range N, d n ∧ 1+∑ n ∈ range N, d n ≤ 3/2 := by
  have t := abs_le.mp ((abs_sum_le_sum_abs d (range N)).trans
    (sum_le_sum (fun n _ => bound n)))
  have s := geometric_budget N
  have p : 0 ≤ (1/2:ℝ)^N := by positivity
  constructor <;> linarith

theorem stationary (f : ℕ → R) (k : ℕ) (h : ∀ i ≥ k, f (i+1)=f i) :
    ∀ n ≥ k, f n=f k := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ i hi ih => exact (h i hi).trans ih

theorem shift_y (t x : ℝ) (ht : t ≠ 0) :
    ((1+t*x)-1)/t = x := by field_simp

theorem split_reserve (Y t x : R) (h : Y=1+t*x) (r : ℕ) :
    (Y-1)^r=t^r*x^r := by rw [h,add_sub_cancel_left,mul_pow]

#print axioms annihilate_one
#print axioms annihilate_two
#print axioms pick_one
#print axioms mixed_pick
#print axioms response
#print axioms geometric_budget
#print axioms reserve
#print axioms stationary
#print axioms shift_y
#print axioms split_reserve
end
end Jet187
