import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring

namespace Sparse203
open Finset
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V]
/-- The input is the averaged stationary heat-bath disagreement inequality.
The prefactor 2*m counts endpoints, even when translated patterns overlap. -/
theorem sparse (p : V → ℝ) (m u t : ℝ) (ht : 0≤t) (high : t≤1/8)
    (nn : ∀ i,0≤p i) (N : V → Finset V) (deg : ∀ i,(N i).card≤6)
    (step : ∀ i,p i≤2*m*u+t*∑ j ∈ N i,p j) (v : V) : p v ≤ 8*m*u := by
  obtain ⟨a,_,ha⟩ := exists_max_image univ p ⟨v,mem_univ v⟩
  have bound : (∑ j ∈ N a,p j) ≤ (6:ℝ)*p a := by
    apply le_trans (sum_le_sum (s:=N a) (fun j _ => ha j (mem_univ j)))
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast deg a) (nn a)
  have e := mul_le_mul_of_nonneg_left bound ht
  have h := mul_le_mul_of_nonneg_right high (nn a)
  linarith only [step a,e,h,ha v (mem_univ v)]

theorem local_error (p : V → ℝ) (m u : ℝ) (hm : 0≤m) (hu : 0≤u)
    (A : Finset V) (ha : (A.card:ℝ)≤2*m) (gap : ∀ i,p i≤8*m*u) :
    ∑ i ∈ A,p i≤16*m^2*u := by
  apply le_trans (sum_le_sum (s:=A) (fun i _ => gap i))
  rw [sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right ha (by positivity : 0≤8*m*u)]

#print axioms sparse
#print axioms local_error
end
end Sparse203
