/-
  Formal Audit of arXiv:2302.10139v3 (Degang Zhang, Mar 2023; Symmetry 2023, 15, 375)
  "Reply to comment on 'Exact Solution for Three-Dimensional Ising Model'
   added by Reply to the Reply by Jacques H.H. Perk"

  Tier: 甲-meta (Defense of 2110.11233)
  Audit Verdict: FALSIFIED (已证伪)
    In this reply, Degang Zhang introduces the dressed spin operator
      σ'^z_{p+a·m} = σ^x_{p+(a-1)m+1} ··· σ^x_{p+a·m-1} σ^z_{p+a·m}
    and treats σ^z_p σ'^z_{p+m} as equivalent to the Ising spin-spin bond σ^z_p σ^z_{p+m}
    on the grounds that both measure the spin state and generate the same local algebra.
    We formalize for m = 2 (3-site block) that:
      1. σ^z_1 (σ^x_2 σ^z_3) ≠ σ^z_1 σ^z_3 as operators on ℝ⁸,
      2. Their expectations on the all-up ferromagnetic ground state |↑↑↑⟩ differ:
         ⟨↑↑↑| σ^z_1 σ^z_3 |↑↑↑⟩ = +1, whereas ⟨↑↑↑| σ^z_1 σ^x_2 σ^z_3 |↑↑↑⟩ = 0 !
         Thus replacing σ^z_p σ^z_{p+m} by σ^z_p σ'^z_{p+m} changes physical observables
         and cannot represent the same 3D Ising Hamiltonian.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section

namespace Audit_2302_10139

open Matrix

def I2 : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 1 else 0
def σz : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then (if i = 0 then 1 else -1) else 0
def σx : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i ≠ j then 1 else 0

def kron {α β : Type} (A : Matrix α α ℝ) (B : Matrix β β ℝ) :
    Matrix (α × β) (α × β) ℝ :=
  fun i j => A i.1 j.1 * B i.2 j.2

abbrev Idx3 := (Fin 2 × Fin 2) × Fin 2

/-- True Ising bond operator σ^z_1 ⊗ I_2 ⊗ σ^z_3. -/
def isingBond : Matrix Idx3 Idx3 ℝ := kron (kron σz I2) σz

/-- Degang Zhang's dressed bond operator σ^z_1 ⊗ σ^x_2 ⊗ σ^z_3. -/
def dressedBond : Matrix Idx3 Idx3 ℝ := kron (kron σz σx) σz

/-- Ferromagnetic all-up basis state |↑↑↑⟩ = e_{(0,0,0)}. -/
def allUp : Idx3 → ℝ := fun i => if i = ((0, 0), 0) then 1 else 0

/-- Expectation value ⟨ψ| M |ψ⟩ on ℝ⁸. -/
def expect (M : Matrix Idx3 Idx3 ℝ) (ψ : Idx3 → ℝ) : ℝ :=
  ∑ i : Idx3, ∑ j : Idx3, ψ i * M i j * ψ j

/-- On the ferromagnetic ground state |↑↑↑⟩, the true Ising bond evaluates to +1,
    while Degang Zhang's dressed operator evaluates to 0! -/
theorem reply_observable_discrepancy :
    expect isingBond allUp = 1 ∧
    expect dressedBond allUp = 0 ∧
    expect isingBond allUp ≠ expect dressedBond allUp := by
  have h1 : expect isingBond allUp = 1 := by
    simp [expect, isingBond, allUp, kron, σz, I2, Fintype.sum_prod_type, Fin.sum_univ_two]
  have h2 : expect dressedBond allUp = 0 := by
    simp [expect, dressedBond, allUp, kron, σz, σx, Fintype.sum_prod_type, Fin.sum_univ_two]
  refine ⟨h1, h2, by linarith⟩

/-- In fact, the dressed bond flips the middle spin:
    ⟨↑↓↑| dressedBond |↑↑↑⟩ = +1, while ⟨↑↓↑| isingBond |↑↑↑⟩ = 0. -/
theorem dressed_bond_flips_middle_spin :
    dressedBond ((0, 1), 0) ((0, 0), 0) = 1 ∧
    isingBond ((0, 1), 0) ((0, 0), 0) = 0 := by
  simp [dressedBond, isingBond, kron, σz, σx, I2]

#print axioms reply_observable_discrepancy
#print axioms dressed_bond_flips_middle_spin

end Audit_2302_10139
end
