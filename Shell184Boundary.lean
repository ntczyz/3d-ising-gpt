import Shell184Diagonal
namespace Shell184
open Finset

theorem tail_geometric (n : ℕ) :
    (∑ j ∈ range n, (5/6:ℝ)^j) = 6-6*(5/6:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,ih,pow_succ]
    ring

/-- Exponentially sparse exceptions, summed over every cut including the top. -/
theorem walls (n : ℕ) (b : ℕ → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ j ∈ range n, |b j| ≤ c*(5/6:ℝ)^j) :
    |∑ j ∈ range n, b j| ≤ 6*c := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  rw [← mul_sum,tail_geometric]
  have p := mul_nonneg hc (pow_nonneg (show (0:ℝ) ≤ 5/6 by norm_num) n)
  linarith only [p]

/-- The two halves come from first return on either side of a shared edge. -/
theorem convolution {I : Type} (s : Finset I) (f g : I → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hf : (∑ i ∈ s, f i) ≤ 1) (hg : (∑ i ∈ s, g i) ≤ 1)
    (h : ∀ i ∈ s, 0 ≤ f i ∧ 0 ≤ g i ∧ (f i ≤ c ∨ g i ≤ c)) :
    (∑ i ∈ s, f i*g i) ≤ 2*c := by
  calc
    _ ≤ ∑ i ∈ s, c*(f i + g i) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨p,q,r⟩ := h i hi
      rcases r with a|a
      · linarith only [mul_le_mul_of_nonneg_right a q,mul_nonneg hc p]
      · linarith only [mul_le_mul_of_nonneg_left a p,mul_nonneg hc q]
    _ ≤ 2*c := by
      rw [← mul_sum,sum_add_distrib]
      linarith only [mul_le_mul_of_nonneg_left hf hc,mul_le_mul_of_nonneg_left hg hc]

/-- Raw counts.  The n interior cuts have labels 0 through n-1.
The extra label n is the two-peak term. -/
theorem all_cuts (n : ℕ) (N P T J A C D F : ℝ) (S b : ℕ → ℝ)
    (hn : 0 < N) (hd : 0 ≤ D)
    (bulk : ∀ j ∈ range n, S j = 2*P-5*(2*N)+b j)
    (top : 2*T = 2*P-4*(2*N)+2*b n)
    (defA : A = (∑ j ∈ range n, S j)+T-J)
    (wall : ∀ j ∈ range (n+1), |b j| ≤ D*N*(5/6:ℝ)^j)
    (chords : |J| ≤ F*N) (step : ((n:ℝ)+2)*|P-9*N| ≤ C*N) :
    |A/N-8*((n:ℝ)+2)| ≤ 11+2*C+(6*D+F) := by
  have w := walls (n+1) b (D*N) (mul_nonneg hd hn.le) wall
  have m : (2:ℝ) ≤ (n:ℝ)+2 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  apply eight _ _ _ _ ((∑ j ∈ range (n+1), b j)-J) _ _ m hn _ step
  · refine (abs_sub _ _).trans ?_
    linarith only [w,chords]
  · rw [defA,sum_range_succ]
    exact combine (range n) _ N P T J S b (b n) (by simp) bulk top

#print axioms tail_geometric
#print axioms walls
#print axioms convolution
#print axioms all_cuts
end Shell184
