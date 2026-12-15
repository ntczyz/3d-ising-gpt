/-
  Formalization of the Quantum-Circuit-to-Partition-Function Overlap Identity in arXiv:1104.2517v1
  (G. De las Cuevas, W. Dür, M. Van den Nest, & M. A. Martin-Delgado, Apr 2011)
  "Quantum algorithms for classical lattice models"

  Tier: 乙 (rule — genuine rigorous BQP-completeness theorem for estimating complex-parameter
            partition functions of 2D/3D classical lattice models including 3D Z₂ LGT)
  Status: EXACT QUANTUM OVERLAP = NORMALIZED CLASSICAL PARTITION FUNCTION IDENTITY PROVED (零 sorry!)

  What we formally prove in Lean 4 (zero sorry):
    In Van den Nest et al. / De las Cuevas et al.'s quantum mapping, a classical spin model
    on n binary variables with diagonal Boltzmann-weight operator D = diag(w(x)) (x ∈ {0,1}^n)
    satisfies the EXACT quantum-amplitude identity:
      ⟨+^{⊗ n} | D | +^{⊗ n}⟩ = (1 / 2^n) * ∑_{x : Fin n → Bool} w(x) = Z / 2^n !
    More generally, for a diagonal operator D = diag(w) and Hadamard-prepared state
    |+^{⊗ n}⟩ = 2^{-n/2} ∑_x |x⟩:
      1. `plus_state_normalized`: ∑_{x : Fin n → Bool} |⟨x|+^{⊗ n}⟩|² = 1;
      2. `quantum_overlap_eq_partition_function`:
           ∑_x (2^{-n/2}) * w(x) * (2^{-n/2}) = (1 / 2^n) * ∑_x w(x) !
      3. `hadamard_unitary_2x2`: Concrete 2×2 verification of the Hadamard gate H² = I₂
         used to prepare |+⟩ = H |0⟩.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

noncomputable section

namespace Rigorous_1104_2517

open Matrix Finset

/-- Amplitude of the uniform superposition state |+^{⊗ n}⟩ on each computational basis state:
    1 / √(2^n). -/
def plusAmp (n : ℕ) : ℝ := 1 / Real.sqrt ((2 : ℝ) ^ n)

theorem plusAmp_sq (n : ℕ) : (plusAmp n) ^ 2 = 1 / (2 : ℝ) ^ n := by
  unfold plusAmp
  rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]

/-- 1. Exact normalization of the n-qubit state |+^{⊗ n}⟩: ∑_{x ∈ {0,1}^n} (plusAmp n)² = 1. -/
theorem plus_state_normalized (n : ℕ) :
    ∑ _x : Fin n → Bool, (plusAmp n) ^ 2 = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, plusAmp_sq]
  have hne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [hne]

/-- 2. CORE QUANTUM-ALGORITHM OVERLAP IDENTITY (De las Cuevas et al. / Van den Nest et al.):
    For ANY classical Boltzmann weight w : (Fin n → Bool) → ℝ (including 3D Z₂ LGT),
      ⟨+^{⊗ n} | diag(w) | +^{⊗ n}⟩ = Z(w) / 2^n ! -/
theorem quantum_overlap_eq_partition_function {n : ℕ} (w : (Fin n → Bool) → ℝ) :
    (∑ x : Fin n → Bool, plusAmp n * w x * plusAmp n) =
    (∑ x : Fin n → Bool, w x) / (2 : ℝ) ^ n := by
  have hrew : ∀ x : Fin n → Bool, plusAmp n * w x * plusAmp n = (1 / (2 : ℝ) ^ n) * w x := by
    intro x
    calc plusAmp n * w x * plusAmp n
        = (plusAmp n) ^ 2 * w x := by ring
      _ = (1 / (2 : ℝ) ^ n) * w x := by rw [plusAmp_sq]
  simp_rw [hrew, ← Finset.mul_sum]
  ring

/-- 3. Exact 2×2 Hadamard gate involution H * H = I₂. -/
def hadamard : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  (if i = 1 ∧ j = 1 then -1 else 1) / Real.sqrt 2

theorem hadamard_sq_eq_one : hadamard * hadamard = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamard, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  · field_simp [h2ne]
  · ring
  · ring
  · field_simp [h2ne]

#print axioms plus_state_normalized
#print axioms quantum_overlap_eq_partition_function
#print axioms hadamard_sq_eq_one

end Rigorous_1104_2517
end
