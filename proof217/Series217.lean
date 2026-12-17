import Kernel202
set_option autoImplicit false
namespace Squeeze217
open Finset
noncomputable section

theorem geometric (P : ℕ→ℝ) (m : ℝ) (h : ∀n:ℕ, |P n-m| ≤1/(2:ℝ)^n) (n k : ℕ) :
    |(P n+∑ i∈Ico n (n+k),(P (i+1)-P i))-m|≤1/(2:ℝ)^(n+k) ∧
    (∑ i∈Ico n (n+k),|P (i+1)-P i|)≤3/(2:ℝ)^n := by
  have eq (a : ℕ→ℝ) :
      (∑ i∈Ico n (n+k),(a (i+1)-a i))=a (n+k)-a n := by
    rw [sum_Ico_eq_sub _ (by omega),sum_range_sub,sum_range_sub]
    ring
  constructor
  · rw [eq]
    rw [show P n+(P (n+k)-P n)=P (n+k) by ring]
    exact h _
  calc
    _ ≤ ∑ i∈Ico n (n+k),(-3/(2:ℝ)^(i+1)- -3/(2:ℝ)^i) := by
      apply sum_le_sum
      intro i _
      apply le_trans (abs_sub_le _ m _)
      rw [abs_sub_comm m (P i)]
      apply le_trans (add_le_add (h (i+1)) (h i))
      rw [pow_succ]
      exact le_of_eq (by field_simp;ring)
    _ ≤ _ := by
      rw [eq (fun i => -3/(2:ℝ)^i)]
      have a : 0≤3/(2:ℝ)^(n+k) := by positivity
      simp only [neg_div]
      linarith

#print axioms geometric
end
end Squeeze217
