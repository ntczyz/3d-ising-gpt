import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MultiScale143
open scoped BigOperators

/-- Linear diameter of the recursively connected four-quadrant square. -/
theorem diameter (d : ℕ → ℕ) (d₀ : d 0=0)
    (step : ∀ h, d (h+1) ≤ 2*d h+3) (h : ℕ) :
    d h + 3 ≤ 3*2^h := by
  induction h with
  | zero => simp [d₀]
  | succ h ih =>
    have a := step h
    rw [pow_succ]
    omega

noncomputable def credit (c : ℝ) (h : ℕ) := c*((h:ℝ)+3)*2^h

theorem credit_step (c : ℝ) (h : ℕ) :
    4*credit c h-credit c (h+1)=c*((h:ℝ)+2)*2^(h+1) := by
  simp only [credit,pow_succ,Nat.cast_add,Nat.cast_one]; ring

/-- At scale h the logarithmic cost of changing the roots of the four children
is bounded by a constant times (h+2)2^(h+1).  Its sum over all levels is linear
in the number 4^h of vertices. -/
theorem all_scales (s : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (step : ∀ h, s (h+1) ≤ 4*s h+c*((h:ℝ)+2)*2^(h+1)) (h : ℕ) :
    s h ≤ 4^h*(s 0+3*c) := by
  have bound : ∀ n, s n+credit c n ≤ 4^n*(s 0+3*c) := by
    intro n
    induction n with
    | zero => simp [credit]; linarith
    | succ n ih =>
      have rec := step n
      have id := credit_step c n
      rw [pow_succ]
      linarith
  have hh := bound h
  have hn : 0 ≤ credit c h := by unfold credit; positivity
  linarith

/-- Counting the two boundary leaves per terminal after a rooted core is trimmed. -/
theorem completed_tree_counts (core edges leaves terminals : ℕ)
    (e : edges+1=core) (balance : 3*core=2*edges+leaves)
    (n : terminals=core+leaves) : leaves=core+2 ∧ terminals=2*(core+1) := by omega

/-- The individual cut bounds and the descendant-size budget give the
amplitude lower bound, before taking logarithms or limits. -/
theorem cut_product {I : Type*} (edges : Finset I) (d b : I → ℝ) (q c B w N : ℝ)
    (hw : 0 ≤ w) (hc : 0 ≤ c)
    (hd : ∀ i ∈ edges, 0 ≤ d i) (hlocal : ∀ i ∈ edges, d i*q^2 ≤ c*(b i)^2)
    (hbudget : (∏ i ∈ edges, b i)^2 ≤ B)
    (hweight : w*(∏ i ∈ edges, d i)=N) :
    N*(q^2)^edges.card ≤ w*c^edges.card*B := by
  have h : (∏ i ∈ edges, d i*q^2) ≤ ∏ i ∈ edges, c*(b i)^2 :=
    Finset.prod_le_prod (fun i hi => mul_nonneg (hd i hi) (sq_nonneg q)) hlocal
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_pow] at h
  calc
    N*(q^2)^edges.card = w*((∏ i ∈ edges, d i)*(q^2)^edges.card) := by rw [←hweight]; ring
    _ ≤ w*(c^edges.card*(∏ i ∈ edges, b i)^2) := mul_le_mul_of_nonneg_left h hw
    _ ≤ w*c^edges.card*B := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_left hbudget (mul_nonneg hw (pow_nonneg hc _))

#print axioms diameter
#print axioms credit_step
#print axioms all_scales
#print axioms completed_tree_counts
#print axioms cut_product
end MultiScale143
