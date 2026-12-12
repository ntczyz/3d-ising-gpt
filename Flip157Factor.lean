import Flip157
import Mathlib.Algebra.Polynomial.BigOperators
open Finset Tile148 Polynomial
open scoped Classical
noncomputable section
namespace Flip157
variable {U J R : Type*} [Fintype U] [Fintype J] [Fintype R] [Nonempty R]

def quotients (w : U → ℝ) : Polynomial ℝ :=
  ∏ p∈univ.filter (fun p : U × U => p.1≠p.2), (X-C (w p.2/w p.1))

theorem repeated (w : U → ℝ) (nz : ∀ i,w i ≠ 0) (r : ℝ) :
    (X-C r)^(univ.filter (atRatio w r)).card ∣ quotients w := by
  let f := fun p : U × U => X-C (w p.2/w p.1)
  have h : univ.filter (atRatio w r) ⊆ univ.filter (fun p : U × U => p.1≠p.2) := by
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2.1⟩
  have e : (X-C r)^(univ.filter (atRatio w r)).card = ∏ p∈univ.filter (atRatio w r),f p := by
    rw [←prod_const]
    refine prod_congr rfl ?_
    intro p hp
    dsimp only [f]
    rw [(div_eq_iff (nz p.1)).mpr (mem_filter.mp hp).2.2]
  rw [e]
  exact prod_dvd_prod_of_subset _ _ f h

theorem binary_factor (w : U → ℝ) (nz : ∀ i,w i ≠ 0) (var : ∃ i j,w i≠w j)
    (bin : Binary w J R) {n : ℕ} (hn : 2*n≤Fintype.card U) :
    ∃ r : ℝ, r≠1 ∧ (X-C r)^n ∣ quotients w := by
  obtain ⟨r,hr,b⟩ := ratio_count w nz var bin
  have e : n≤(univ.filter (atRatio w r)).card := by omega
  exact ⟨r,hr,dvd_trans (pow_dvd_pow _ e) (repeated w nz r)⟩

#print axioms binary_factor
end Flip157
