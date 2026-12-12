import OrbitMix149
import Pauli149Law
open Finset Filter Tile148 Pauli149
open scoped BigOperators Matrix Topology
noncomputable section
namespace OrbitInsert149
variable {I : Type*} [Fintype I] [DecidableEq I]
theorem T_positive (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 0<q)
    (E : Finset (I × I)) (x y : Config I) : 0 < T t q E x y := by
  rw [T,Matrix.mul_diagonal,Matrix.diagonal_mul]
  refine mul_pos (mul_pos (half_pos q hq _ _) ?_) (half_pos q hq _ _)
  exact prod_pos fun i _ => div_pos (pair_range t ht lt _ _) (by norm_num)

theorem T_symmetric (t q : ℝ) (E : Finset (I × I)) : (T t q E)ᵀ=T t q E := by
  rw [T,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.diagonal_transpose,V_symm,mul_assoc]

theorem ordinary (t q α : ℝ) (ht : 0<t) (lt : t<1) (hq : 1≤q) (ha : 0<α)
    (E : Finset (I × I)) (v : Config I → ℝ)
    (pv : ∀ x, 0<v x) (hv : ∑ i, v i * v i = 1)
    (eig : ∀ x, Pauli149.act x v (T t q E) = α*v x) :
    Fixed (α⁻¹ • T t q E) v ∧ EvenLimit (α⁻¹ • T t q E) (projector v) := by
  have f : Fixed (α⁻¹ • T t q E) v := by
    intro i
    simp only [Matrix.smul_apply,smul_eq_mul,mul_assoc,←mul_sum]
    change α⁻¹ * Pauli149.act i v (T t q E)=v i
    rw [eig,inv_mul_cancel_left₀ ha.ne']
  refine ⟨f,convergence f ?_ ?_ pv hv⟩
  · rw [Matrix.transpose_smul,T_symmetric]
  · exact fun i j => mul_pos (inv_pos.mpr ha) (T_positive t q ht lt (by linarith) E i j)

/-- All positive, normalized eigenpairs of the real transfer give the same
    explicitly nonnegative formula. No hypothesis on convergence. -/
theorem connected_ising (t q α : ℝ) (ht : 0<t) (lt : t<1) (hq : 1≤q) (ha : 0<α)
    (E : Finset (I × I)) (v : Config I → ℝ)
    (pv : ∀ x, 0<v x) (hv : ∑ i, v i * v i = 1)
    (eig : ∀ x, Pauli149.act x v (T t q E) = α*v x)
    (a b : List I) (d : ℕ) :
    cov (α⁻¹ • T t q E) (projector v) a b d =
      connectedSum (((q^E.card/α)*(q^E.card/α)) • Mirror149.P t q E)
        (projector v) a b d ∧
    0 ≤ cov (α⁻¹ • T t q E) (projector v) a b d := by
  obtain ⟨f,lim⟩ := ordinary t q α ht lt hq ha E v pv hv eig
  have e : (q^E.card/α) • Mirror149.normT t q E=α⁻¹ • T t q E := by
    rw [Mirror149.normT,smul_smul]
    congr 1
    field_simp
    ring
  have g := fixed_proj f
  rw [←e] at g lim ⊢
  exact ising_cov t q _ ht.le lt.le hq E v hv g lim a b d

#print axioms T_positive
#print axioms ordinary
#print axioms connected_ising
end OrbitInsert149
