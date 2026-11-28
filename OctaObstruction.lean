import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OctaObstruction
open scoped BigOperators

-- A and B omit the chosen edge and have the two source labels.
theorem edge_flip (u A B : ℝ) (hu : 0≤u) (hu' : u≤1) (hB : 0≤B) :
    u*(A+u*B) ≤ B+u*A := by
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hu') (show 0≤1+u by linarith)) hB]

-- Each row at height ±j has 2(R-j)+1 sites and R-j available disjoint pairs.
theorem row_count (R : ℕ) : R + 2*(∑ i ∈ Finset.range R, i) = R^2 := by
  induction R with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    calc n+1 + 2*((∑ i ∈ Finset.range n,i)+n)
          = (n + 2*(∑ i ∈ Finset.range n,i)) + (2*n+1) := by ring
      _ = (n+1)^2 := by rw [ih]; ring

theorem subset_weight {α : Type*} [DecidableEq α] (s : Finset α) (v : ℝ) :
    (∑ A ∈ s.powerset, v^A.card) = (1+v)^s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_not_mem ha, pow_succ]
    have h : (∑ A ∈ s.powerset, v^(insert a A).card) = v*(∑ A ∈ s.powerset,v^A.card) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A hA
      have hn : a ∉ A := fun hx => ha ((Finset.mem_powerset.mp hA) hx)
      rw [Finset.card_insert_of_not_mem hn,pow_succ,mul_comm]
    rw [h,ih]; ring

theorem matching_floor {α : Type*} [DecidableEq α] (s : Finset α) (u : ℝ)
    (hu : 0≤u) (moment : Finset α → ℝ)
    (hm : ∀ A ∈ s.powerset, u^A.card ≤ moment A) :
    (1+u^2)^s.card ≤ ∑ A ∈ s.powerset, (moment A)^2 := by
  rw [← subset_weight]
  apply Finset.sum_le_sum
  intro A hA
  have h := pow_le_pow_left (pow_nonneg hu A.card) (hm A hA) 2
  simpa [← pow_mul, Nat.mul_comm] using h

theorem log_loss (u full kept cap : ℝ) (q : ℕ)
    (hfull : (1+u^2)^q ≤ full) (hkept : 0<kept) (hcap : kept≤cap) :
    q*Real.log (1+u^2)-Real.log cap ≤ Real.log full-Real.log kept := by
  have hp : 0<1+u^2 := by positivity
  have h1 := Real.log_le_log (pow_pos hp q) hfull
  rw [Real.log_pow] at h1
  linarith [Real.log_le_log hkept hcap]

#print axioms matching_floor
#print axioms row_count
#print axioms edge_flip
#print axioms log_loss
end OctaObstruction
