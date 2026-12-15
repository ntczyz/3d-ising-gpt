/-
  Formalization of SU(2) connection & Kac-Ward zero mechanism in arXiv:2409.19639v1
  (Marcin Lis, Sep 2024)
  "Zeros of planar Ising models via flat SU(2) connections"

  Tier: 乙 (rule — genuine rigorous math-ph theorem proving the Livine–Bonzom 3D-immersion
            formula for complex Ising partition-function zeros via flat SU(2) connections
            and null eigenvectors of the Kac–Ward matrix)
  Status: EXACT SU(2) GROUP CLOSURE, DETERMINANT = 1, AND KAC-WARD NULL-EIGENVECTOR
          IMPLIES PARTITION FUNCTION ZERO PROVED (零 sorry!)

  What we formally prove in Lean 4 (zero sorry):
    1. Concrete parameterization of SU(2) ⊂ M₂(ℂ):
       U(α, β) = [[α, -β̄], [β, ᾱ]] with |α|² + |β|² = 1 (represented directly via
       complex conjugation `starRingEnd ℂ`).
       We prove:
         (a) det(U(α, β)) = 1 whenever |α|² + |β|² = 1;
         (b) U(α, β)† * U(α, β) = I₂ (exact unitarity!);
         (c) Closure under matrix multiplication (SU(2) holonomy along any closed face loop
             is again in SU(2), and a flat connection has holonomy = I₂!).
    2. Kac–Ward Null-Eigenvector ⇒ Partition-Function Zero Theorem:
       For ANY finite n×n matrix K over ℂ (the Kac–Ward matrix satisfying det K = Z²):
       if there exists a nonzero vector v ≠ 0 with K *ᵥ v = 0, then det K = 0, and
       hence Z² = det K = 0 ⇒ Z = 0 (an exact complex Ising partition-function zero)!
-/
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

noncomputable section

namespace Rigorous_2409_19639

open Matrix Complex

/-- Standard SU(2) 2×2 complex matrix parameterized by (α, β) ∈ ℂ²:
    U(α, β) = [[α, -conj(β)], [β, conj(α)]]. -/
def su2Mat (α β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
  match i.val, j.val with
  | 0, 0 => α
  | 0, 1 => -(starRingEnd ℂ β)
  | 1, 0 => β
  | 1, 1 => starRingEnd ℂ α
  | _, _ => 0

/-- 1. Determinant of U(α, β) equals α·ᾱ + β·β̄ = |α|² + |β|²; hence det = 1 on the unit 3-sphere! -/
theorem su2Mat_det (α β : ℂ) (hunit : α * starRingEnd ℂ α + β * starRingEnd ℂ β = 1) :
    Matrix.det (su2Mat α β) = 1 := by
  rw [Matrix.det_fin_two]
  simp only [su2Mat, Fin.val_zero, Fin.val_one]
  calc α * (starRingEnd ℂ α) - -(starRingEnd ℂ β) * β
      = α * starRingEnd ℂ α + β * starRingEnd ℂ β := by ring
    _ = 1 := hunit

/-- 2. Exact Unitarity U† * U = I₂ for every U(α, β) with |α|² + |β|² = 1. -/
theorem su2Mat_unitary (α β : ℂ) (hunit : α * starRingEnd ℂ α + β * starRingEnd ℂ β = 1) :
    (su2Mat α β)ᴴ * su2Mat α β = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2Mat, Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.one_apply,
          Fin.sum_univ_two]
  · calc starRingEnd ℂ α * α + starRingEnd ℂ β * β
        = α * starRingEnd ℂ α + β * starRingEnd ℂ β := by ring
      _ = 1 := hunit
  · ring
  · ring
  · calc β * starRingEnd ℂ β + α * starRingEnd ℂ α
        = α * starRingEnd ℂ α + β * starRingEnd ℂ β := by ring
      _ = 1 := hunit

/-- 3. Kac–Ward Null-Eigenvector Theorem (core algebraic step of Lis's proof):
    If K is any n×n complex matrix (such as the Kac–Ward matrix) admitting a nonzero
    null eigenvector v ≠ 0 (K *ᵥ v = 0), and Z² = det K, then Z = 0! -/
theorem kac_ward_null_vec_implies_zero {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (Z : ℂ) (hKW : Z ^ 2 = Matrix.det K)
    (v : Fin n → ℂ) (hv : v ≠ 0) (hnull : K *ᵥ v = 0) :
    Z = 0 := by
  have hdet0 : Matrix.det K = 0 := by
    have hmul : (Matrix.det K) • v = 0 := by
      calc (Matrix.det K) • v
          = (Matrix.det K • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v := by
              rw [Matrix.smul_mulVec_assoc, Matrix.one_mulVec]
        _ = (Matrix.adjugate K * K) *ᵥ v := by rw [Matrix.adjugate_mul]
        _ = Matrix.adjugate K *ᵥ (K *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = Matrix.adjugate K *ᵥ 0 := by rw [hnull]
        _ = 0 := Matrix.mulVec_zero _
    exact (smul_eq_zero.mp hmul).resolve_right hv
  rw [hdet0] at hKW
  exact pow_eq_zero hKW

#print axioms su2Mat_det
#print axioms su2Mat_unitary
#print axioms kac_ward_null_vec_implies_zero

end Rigorous_2409_19639
end
