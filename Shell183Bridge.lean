import Shell183Count
namespace Shell183
open Real

theorem log_bounds (r x B : ℝ) (hr : 0 ≤ r)
    (harm : HasSum (fun j : ℕ => r^(j+1) / ((j:ℝ)+1)) x)
    (meet : HasSum (fun j : ℕ => U (j+1) * r^(j+1)) (B-1)) :
    1 + x/3 ≤ B ∧ B ≤ 1 + x := by
  have low : x ≤ 3*(B-1) := by
    refine hasSum_le ?_ harm (meet.mul_left 3)
    intro j
    have p : 0 < (j:ℝ)+1 := by positivity
    rw [div_le_iff p]
    have h := mul_le_mul_of_nonneg_right (collision_bound j).1 (pow_nonneg hr (j+1))
    linarith only [h]
  have hi : B-1 ≤ x := by
    refine hasSum_le ?_ meet harm
    intro j
    have p : 0 < (j:ℝ)+1 := by positivity
    have b := collision_bound j
    have v : 0 ≤ U (j+1) := le_of_mul_le_mul_left (by linarith only [b.1]) p
    rw [le_div_iff p]
    have h := mul_le_mul_of_nonneg_right
      (show ((j:ℝ)+1)*U (j+1) ≤ 1 by linarith only [b.2,v]) (pow_nonneg hr (j+1))
    linarith only [h]
  constructor <;> linarith

theorem tail_compare (f g : ℕ → ℝ) (x B v : ℝ) (hx : 0 ≤ x)
    (sand : ∀ j, f j ≤ 2*g j ∧ g j ≤ 4*f j)
    (first : HasSum (fun j => f j*(1-(1-exp (-x))^(j+2))) (1/B-exp (-x)/3))
    (realized : HasSum (fun j => g j*(1-(1-exp (-x))^(j+2))) v) :
    1/B-exp (-x)/3 ≤ 2*v ∧ v ≤ 4*(1/B-exp (-x)/3) := by
  have p : 0 ≤ 1-exp (-x) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have w (j : ℕ) : 0 ≤ 1-(1-exp (-x))^(j+2) :=
    sub_nonneg.mpr (pow_le_one _ p (by linarith [exp_pos (-x)]))
  constructor
  · refine hasSum_le ?_ first (realized.mul_left 2)
    intro j
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (sand j).1 (w j)
  · refine hasSum_le ?_ realized (first.mul_left 4)
    intro j
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (sand j).2 (w j)

theorem exp_small (x : ℝ) (hx : 1 ≤ x) : 2*x*exp (-x) ≤ 1 := by
  rw [exp_neg,← div_eq_mul_inv,div_le_iff (exp_pos _),one_mul]
  have t := pow_le_pow_left (show 0 ≤ x/2+1 by linarith) (add_one_le_exp (x/2)) 2
  rw [sq (exp _),← exp_add,show x/2+x/2=x by ring] at t
  linarith [sq_nonneg (x-2)]

/-- Only path-count and analytic identifications enter as hypotheses. -/
theorem exclude_bridge (f g : ℕ → ℝ) {L : ℝ} (hL : 1 ≤ L)
    {v : ℕ → ℝ → ℝ} (h : Jet L v)
    (sand : ∀ j, f j ≤ 2*g j ∧ g j ≤ 4*f j)
    (series : ∀ x, L ≤ x → ∃ B : ℝ,
       HasSum (fun j : ℕ => (1-exp (-x))^(j+1)/((j:ℝ)+1)) x ∧
       HasSum (fun j : ℕ => U (j+1)*(1-exp (-x))^(j+1)) (B-1) ∧
       HasSum (fun j => f j*(1-(1-exp (-x))^(j+2))) (1/B-exp (-x)/3) ∧
       HasSum (fun j => g j*(1-(1-exp (-x))^(j+2))) (v 0 x))
    (k : ℕ) (s : Finset ℕ) (a : ℕ → ℝ) (M : ℝ) :
    ¬ ∀ x, L ≤ x → |v k x + ∑ i ∈ s, a i*v (i+(k+1)) x| ≤ M*exp (-x) := by
  apply from_return h (show (0:ℝ) < 1/3 by norm_num) (show (0:ℝ) < 2 by norm_num) _ k s a M
  intro x hx
  obtain ⟨B,p,b,d,e⟩ := series x hx
  have l := hL.trans hx
  have r : 0 ≤ 1-exp (-x) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have z := log_bounds _ x B r p b
  exact ⟨B,by linarith [z.1],by linarith,by linarith [z.1],by linarith [z.2],
    exp_small x l,tail_compare f g x B _ (by linarith) sand d e⟩

#print axioms log_bounds
#print axioms tail_compare
#print axioms exp_small
#print axioms exclude_bridge
end Shell183
