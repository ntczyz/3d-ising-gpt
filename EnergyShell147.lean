import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace EnergyShell147
open scoped BigOperators

/-- Adding the two orders of the upper bond cancels the crossed spin contractions. -/
theorem bond_covariance (four bottom top parallel crossed : ℝ) :
    (four-bottom*top+parallel-crossed)/2 +
    (four-bottom*top+crossed-parallel)/2 = four-bottom*top := by ring

/-- The covariance of two energies in a finite weighted spin ensemble.
The four coefficients are obtained by multiplying two insertion factors. -/
theorem marked_ensemble {ι : Type*} (s : Finset ι) (w p q : ι → ℝ)
    (Z : ℝ) (nonzero : Z ≠ 0) :
    (Z * (∑ i ∈ s, w i*p i*q i) -
      (∑ i ∈ s, w i*p i)*(∑ i ∈ s, w i*q i))/Z^2 =
      (∑ i ∈ s, w i*p i*q i)/Z -
      ((∑ i ∈ s, w i*p i)/Z)*((∑ i ∈ s, w i*q i)/Z) := by
  field_simp
  <;> ring

/-- With the origin removed, a source on the four nearest neighbours has
resolvent given by the reciprocal on-site return. This works with any
finite list of incoming edge weights and arbitrary functions off the origin. -/
theorem star_resolvent {ι : Type*} (s : Finset ι) (v g : ι → ℝ)
    (free : ι → ι → ℝ) (z G : ℝ) (nz : G ≠ 0)
    (row0 : ∑ i ∈ s, v i*g i = z*G-1)
    (rows : ∀ i ∈ s, ∑ j ∈ s, v j*free i j = z*g i) :
    (∑ i ∈ s, v i * (∑ j ∈ s, v j*(free i j-g i*g j/G))) = z-1/G := by
  have row (i : ι) (hi : i ∈ s) :
      (∑ j ∈ s, v j*(free i j-g i*g j/G)) = g i/G := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, rows i hi]
    have eq (j : ι) : v j*(g i*g j/G) = (g i/G)*(v j*g j) := by ring
    simp_rw [eq]
    rw [←Finset.mul_sum, row0]
    field_simp
    <;> ring
  calc
    _ = ∑ i ∈ s, v i*(g i/G) := Finset.sum_congr rfl fun i hi => by rw [row i hi]
    _ = (∑ i ∈ s, v i*g i)/G := by simp_rw [←mul_div_assoc]; rw [Finset.sum_div]
    _ = _ := by rw [row0]; field_simp <;> ring

end EnergyShell147
#print axioms EnergyShell147.bond_covariance
#print axioms EnergyShell147.marked_ensemble
#print axioms EnergyShell147.star_resolvent
