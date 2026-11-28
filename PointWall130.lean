import ZeroFree99
namespace PointWall130
open scoped BigOperators
variable {F : Type*} [NormedField F]

theorem product (L : List F) (M : ℝ) (hm : 1≤M) (h : ∀ x∈L, ‖x‖≤M) :
    ‖L.prod‖ ≤ M^L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.prod_cons,norm_mul,List.length_cons,pow_succ,mul_comm (M^xs.length)]
    exact mul_le_mul (h _ (by simp)) (ih (fun y hy => h _ (by simp [hy])))
      (norm_nonneg _) (by linarith)

theorem step (R E : F) (M : ℝ) (hm : 1≤M) (small : ‖E‖*M≤M-1)
    (id : R*(1+E)=1) : ‖R‖≤M ∧ ‖1-R‖≤M-1 := by
  obtain ⟨_,ne,bound⟩ := ZeroFree99.norm_step E M hm small
  have exactInv : R=(1+E)⁻¹ := by
    calc
      R = R*((1+E)*(1+E)⁻¹) := by rw [mul_inv_cancel ne,mul_one]
      _ = (1+E)⁻¹ := by rw [←mul_assoc,id,one_mul]
  have nr : ‖R‖ ≤ M := exactInv ▸ bound
  have defect : 1-R=R*E := by
    rw [mul_add,mul_one] at id
    rw [←id,add_sub_cancel_left]
  refine ⟨nr,?_⟩
  rw [defect,norm_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_left nr (norm_nonneg E)).trans small

theorem nonzero (Z Zdel E : F) (M : ℝ) (hm : 1≤M) (small : ‖E‖*M≤M-1)
    (nz : Zdel≠0) (eqn : Z=Zdel*(1+E)) : Z≠0 := by
  rw [eqn]
  exact mul_ne_zero nz (ZeroFree99.norm_step E M hm small).2.1

-- M times the norm of the correction is charged to the incompatible set,
-- including the anchor; its other deletions are listed explicitly.
theorem weighted {I : Type*} (A : Finset I) (w : I → F) (d : I → List F)
    (M : ℝ) (hm : 1≤M) (hd : ∀ i∈A, ∀ x∈d i, ‖x‖≤M)
    (budget : (∑ i∈A, ‖w i‖*M^((d i).length+1))≤M-1) :
    ‖∑ i∈A,w i*(d i).prod‖*M ≤ M-1 := by
  have hm0 : 0≤M := by linarith
  calc
    _ ≤ (∑ i∈A, ‖w i*(d i).prod‖)*M :=
      mul_le_mul_of_nonneg_right (norm_sum_le _ _) hm0
    _ ≤ _ := by
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum (s:=A) (g:=fun i => ‖w i‖*M^((d i).length+1)) ?_).trans budget
      intro i hi
      dsimp only
      rw [norm_mul,pow_succ,←mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (product _ _ hm (hd i hi)) (norm_nonneg _)) hm0
end PointWall130

