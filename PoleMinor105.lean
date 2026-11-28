import PhysicalLog105

namespace PoleRank105
open Matrix Filter Finset
open scoped Topology BigOperators
noncomputable section
variable {m : ℕ}
abbrev M (m : ℕ) := Matrix (Fin m) (Fin m) ℂ
def reciprocal (A : M m) : M m := fun i j => (A i j)⁻¹
def cleared (A : M m) : M m := fun i j => ∏ k ∈ univ.erase j,A i k

theorem diagonal_test (A : M m) (diag : ∀ i,A i i=0)
    (off : ∀ i j,i≠j → A i j≠0) : (cleared A).det≠0 := by
  have h : cleared A = diagonal (fun i => cleared A i i) := by
    ext i j
    by_cases hij : i=j
    · subst j; simp
    · rw [diagonal_apply_ne _ hij]
      exact Finset.prod_eq_zero (mem_erase.mpr ⟨hij,mem_univ i⟩) (diag i)
  rw [h,det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact off i j (mem_erase.mp hj).1.symm

theorem clear_scale (A : M m) (nz : ∀ i j,A i j≠0) :
    cleared A=diagonal (fun i => ∏ k,A i k) * reciprocal A := by
  ext i j
  rw [diagonal_mul]
  change (∏ k ∈ univ.erase j,A i k)=(∏ k,A i k)*(A i j)⁻¹
  rw [←Finset.prod_erase_mul _ _ (mem_univ j),mul_assoc,mul_inv_cancel (nz i j),mul_one]

end
end PoleRank105
