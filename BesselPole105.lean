import PoleMinor105
namespace BesselPole105
open BigOperators Filter
noncomputable section
def term (x : ℝ) (n : ℕ) : ℝ := x^n/(n.factorial:ℝ)^2
def b (x : ℝ) := ∑' n,term x n
theorem summ (x : ℝ) : Summable (term x) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ (Real.summable_pow_div_factorial |x|)
  intro n
  have h : (1:ℝ)≤n.factorial := by exact_mod_cast Nat.factorial_pos n
  simp only [term,Real.norm_eq_abs,abs_div,abs_pow,Nat.abs_cast]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith

theorem sign : b (-2)<0 := by
  let a := term (-2)
  have st (k : ℕ) : |a (k+1)|=|a k| *(2/((k:ℝ)+1)^2) := by
    dsimp [a,term]; rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    simp only [abs_div,abs_mul,abs_pow,Nat.abs_cast,abs_of_nonneg (by positivity : (0:ℝ)≤(k:ℝ)+1)]
    norm_num; rw [mul_pow,div_eq_mul_inv, mul_inv_rev]; ring
  have cap (n : ℕ) : a (n+4) ≤ |a 4| *(1/2)^n := by
    apply (le_abs_self _).trans
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show n+1+4=n+4+1 by omega,st,pow_succ (1/2:ℝ) n,←mul_assoc]
      apply mul_le_mul ih _ (by positivity) (by positivity)
      apply (div_le_iff (by positivity : (0:ℝ)<((n+4:ℕ)+1:ℝ)^2)).mpr
      push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) n,sq_nonneg (n:ℝ)]
  have geo := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_left |a 4|
  have tail := tsum_le_tsum cap ((summable_nat_add_iff 4).mpr (summ (-2))) geo
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)] at tail
  have cut := sum_add_tsum_nat_add 4 (summ (-2))
  change (∑ n ∈ Finset.range 4,a n)+(∑' n,a (n+4))=b (-2) at cut
  have head : (∑ n∈Finset.range 4,a n) = -2/9 := by norm_num [a,term,Finset.sum_range_succ,Nat.factorial]
  rw [head] at cut
  have four : |a 4| = 1/36 := by norm_num [a,term,Nat.factorial,abs_of_pos]
  rw [four] at tail
  norm_num at tail

  linarith
theorem root : ∃ x∈Set.Icc (-2:ℝ) 0,b x=0 := by
  have cont : ContinuousOn b (Set.Icc (-2) 0) := by
    intro x _
    apply tendsto_tsum_of_dominated_convergence (summ 2)
    · intro k
      exact (((continuous_id.pow k).div_const _).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (a:=x) (s:=Set.Icc (-2) 0)] with y hy
      intro n
      simp only [term,Real.norm_eq_abs,abs_div,abs_pow,Nat.abs_cast]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left (abs_nonneg _) (abs_le.mpr ⟨hy.1,hy.2.trans (by norm_num)⟩) n
  have one : b 0=1 := by
    unfold b
    rw [tsum_eq_single 0 (fun k hk => by simp [term,zero_pow hk])]
    simp [term]
  exact intermediate_value_Icc (by norm_num : (-2:ℝ)≤0) cont ⟨sign.le,one.ge.trans' (by norm_num)⟩
end
end BesselPole105
#print axioms BesselPole105.sign
