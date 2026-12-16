import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CompareMethods
open Finset
open scoped BigOperators
noncomputable section
variable {I : Type*}

/-- W i j is the layer weight at the symmetric difference, c the vacuum
weight. The old factor multiplies columns, the later one multiplies rows. -/
theorem same_matrix (W : I → I → ℝ) (D : I → ℝ) (c : ℝ)
    (h : ∀ i j,W i j=W j i) (i j : I) :
    W j i * D i / c = D i * (W i j / c) := by rw [h j i];ring

/-- Removing the product of the means from the nonempty block is an
equivalent equation once the vacuum row is imposed. No inverse is assumed. -/
theorem feedback_same (S : Finset I) (H : I → I → ℝ) (g m b : I → ℝ)
    (L : ℝ) (hv : L=1+∑ j∈S,g j*m j) (i : I) :
    (L*m i=b i+∑ j∈S,H i j*m j) ↔
    (L*m i=L*b i+∑ j∈S,(H i j-b i*g j)*m j) := by
  have e : (∑ j∈S,(H i j-b i*g j)*m j) =
      (∑ j∈S,H i j*m j)-b i*(∑ j∈S,g j*m j) := by
    rw [mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e,hv]
  constructor <;> intro h <;> linarith only [h]

theorem radius_budget (M R : ℕ) (hm : 3≤M) (hr : R=(M+1)/4) :
    1≤R ∧ (4*R-1)^3≤M^3 ∧ M≤6*R := by
  exact ⟨by omega,Nat.pow_le_pow_left (by omega) _,by omega⟩

theorem direct (M R c err : ℝ) (hm : 0<M) (hr : 0<R) (hc : 0≤c)
    (h : M≤6*R) (prev : err≤c*(108/R)) : err≤c*(648/M) := by
  refine prev.trans (mul_le_mul_of_nonneg_left ?_ hc)
  rw [div_le_div_iff hr hm]
  linarith only [h]

#print axioms same_matrix
#print axioms feedback_same
#print axioms radius_budget
#print axioms direct
end
end CompareMethods
