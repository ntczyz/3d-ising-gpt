import OrbitConnected149
/-! Finite-section convergence from the positive principal eigenvector,
    with an explicit scalar contraction. No diagonalization of M is required. -/
open Finset Filter Tile148 Pauli149
open scoped BigOperators Matrix Topology
noncomputable section
namespace OrbitInsert149
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {M : Mat I} {v : Config I → ℝ}
def Fixed (M : Mat I) (v : Config I → ℝ) := ∀ i, ∑ j, M i j * v j = v i

theorem fixed_proj (f : Fixed M v) : M * projector v = projector v := by
  ext i j
  simp only [Matrix.mul_apply,projector,Matrix.of_apply,←mul_assoc,←sum_mul,f i]

theorem fixed_other (f : Fixed M v) (symm : Mᵀ=M) : projector v * M = projector v := by
  have h := congrArg Matrix.transpose (fixed_proj f)
  have p : (projector v)ᵀ=projector v := by
    ext i j
    exact mul_comm _ _
  simpa only [Matrix.transpose_mul,p,symm] using h

theorem minorant (pos : ∀ i j, 0<M i j) (pv : ∀ i, 0<v i) :
    ∃ r : ℝ, 0<r ∧ r≤1 ∧ ∀ i j, r * (v i * v j) ≤ M i j := by
  let f := fun p : Config I × Config I => M p.1 p.2 / (v p.1 * v p.2)
  obtain ⟨a,_,mn⟩ := exists_min_image univ f ⟨(plus,plus),mem_univ _⟩
  have ap : 0 < f a := div_pos (pos _ _) (mul_pos (pv _) (pv _))
  refine ⟨min (f a) 1,lt_min ap one_pos,min_le_right _ _,?_⟩
  intro i j
  exact (le_div_iff (mul_pos (pv i) (pv j))).mp
    ((min_le_left _ _).trans (mn (i,j) (mem_univ _)))

theorem residual_step (f : Fixed M v) (symm : Mᵀ=M)
    (hv : ∑ i, v i * v i = 1) (r : ℝ) (n : ℕ) :
    M^(n+1) - projector v = (M-r • projector v) * (M^n-projector v) := by
  have k : projector v * M^n=projector v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,←mul_assoc,ih,fixed_other f symm]
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,
    Matrix.mul_sub,k,unit_proj v hv,sub_self,smul_zero,sub_zero,fixed_proj f,pow_succ']

theorem mix_bound (f : Fixed M v) (symm : Mᵀ=M) (pv : ∀ i, 0<v i)
    (hv : ∑ i, v i * v i = 1) (r : ℝ)
    (bound : ∀ i j, r * (v i * v j) ≤ M i j)
    (n : ℕ) (i j : Config I) :
    |(M^n) i j - projector v i j| ≤ (1-r)^n * (v i / v j) := by
  have vj : v j * v j ≤ 1 :=
    (single_le_sum (s:=univ) (f:=fun x => v x * v x)
      (fun x _ => mul_self_nonneg _) (mem_univ j)).trans hv.le
  induction n generalizing i with
  | zero =>
    rw [pow_zero,pow_zero,one_mul,Matrix.one_apply,projector,Matrix.of_apply]
    by_cases ij : i=j
    · subst i
      rw [if_pos rfl,div_self (pv j).ne',abs_of_nonneg (sub_nonneg.mpr vj)]
      exact sub_le_self _ (mul_self_nonneg _)
    · rw [if_neg ij,zero_sub,abs_neg,abs_of_pos (mul_pos (pv i) (pv j))]
      apply (le_div_iff (pv j)).mpr
      rw [mul_assoc]
      exact mul_le_of_le_one_right (pv i).le vj
  | succ n ih =>
    let A : Mat I := M-r • projector v
    have row : ∑ k, A i k * v k = (1-r) * v i := by
      simp only [A,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
        projector,Matrix.of_apply,sub_mul,sum_sub_distrib,f i]
      have e : ∑ k, r * (v i * v k) * v k = r * v i := by
        simp only [mul_assoc,←mul_sum,hv,mul_one]
      rw [e,one_mul]
    change |(M^(n+1)-projector v) i j| ≤ _
    rw [residual_step f symm hv r n,Matrix.mul_apply]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ k, A i k * ((1-r)^n * (v k/v j)) := by
        apply sum_le_sum
        intro k _
        have nn : 0 ≤ A i k := sub_nonneg.mpr (bound _ _)
        rw [abs_mul,abs_of_nonneg nn]
        exact mul_le_mul_of_nonneg_left (ih k) nn
      _ = (1-r)^(n+1) * (v i / v j) := by
        calc
          _ = (1-r)^n * (∑ k, A i k * v k) / v j := by
            rw [mul_sum,sum_div]
            apply sum_congr rfl
            intro k _
            ring
          _ = _ := by rw [row,pow_succ]; ring

theorem convergence (f : Fixed M v) (symm : Mᵀ=M) (pos : ∀ i j, 0<M i j)
    (pv : ∀ i, 0<v i) (hv : ∑ i, v i * v i = 1) : EvenLimit M (projector v) := by
  obtain ⟨r,rp,r1,bd⟩ := minorant pos pv
  intro i j
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr r1) (sub_lt_self 1 rp)
  have lim : Tendsto (fun n : ℕ => (1-r)^(n+n) * (v i/v j)) atTop (𝓝 0) := by
    simpa [pow_add] using (t.mul t).mul_const (v i/v j)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => by rw [Real.norm_eq_abs]; exact mix_bound f symm pv hv r bd _ _ _) lim

#print axioms minorant
#print axioms mix_bound
#print axioms convergence
end OrbitInsert149
