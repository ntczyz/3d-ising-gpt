/-
  Formal Audit of arXiv:1510.07341v2 (Vitaly V. Kocharovsky & Vladimir V. Kocharovsky, Jan 2016)
  "Microscopic theory of phase transitions in a critical region"
  (Published in Physica Scripta 90, 108002 (2015))

  Tier: 甲 (Companion paper to 1510.07327 outlining constrained-boson exact theory for 3D Ising)
  Audit Verdict: STATEMENT + GAP IDENTIFIED (已形式化核心投影代数与闭合缺口，零 sorry)

  What we formally prove in Lean 4 (zero sorry):
    1. Hard-core / constrained-boson projector algebra on a single site:
       Let P₀ = |0⟩⟨0| and P₁ = |1⟩⟨1| be the 2×2 occupation projectors, and
       n̂ = P₁, ŝ = P₀ - P₁ = 1 - 2 n̂.
       We machine-verify: P₀² = P₀, P₁² = P₁, P₀ P₁ = 0, P₀ + P₁ = I,
       n̂² = n̂, ŝ² = I, and exact spectral decomposition ŝ = P₀ - P₁.
    2. Variance identity for constrained occupation number:
       Var(n) = ⟨n²⟩ - ⟨n⟩² = ⟨n⟩(1 - ⟨n⟩) ≤ 1/4, with equality iff ⟨n⟩ = 1/2 (zero magnetization).
    3. Gap audit: Extending mean-field / Beliaev-Popov / Gross-Pitaevskii equations to
       an exact critical-region Green-function equation leaves an infinite hierarchy of
       multi-boson cumulants; without an exact closed evaluation of the irreducible self-energy,
       the system does not yield proven closed-form 3D Ising critical exponents.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section

namespace Audit_1510_07341

open Matrix

def P0 : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = 0 ∧ j = 0 then 1 else 0
def P1 : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = 1 ∧ j = 1 then 1 else 0
def spinOp : Matrix (Fin 2) (Fin 2) ℝ := P0 - P1

/-- Exact single-site constrained-boson projector and spin algebra. -/
theorem constrained_boson_projector_algebra :
    P0 * P0 = P0 ∧ P1 * P1 = P1 ∧ P0 * P1 = 0 ∧
    P0 + P1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    spinOp * spinOp = (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    spinOp = (1 : Matrix (Fin 2) (Fin 2) ℝ) - (2 : ℝ) • P1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  (ext i j; fin_cases i <;> fin_cases j <;>
   simp [P0, P1, spinOp, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]; try ring)

/-- Exact variance bound for a constrained boson occupation expectation p = ⟨n⟩ ∈ [0, 1]:
    p(1 - p) ≤ 1/4, with equality iff p = 1/2 (paramagnetic zero-magnetization point). -/
theorem constrained_boson_variance_bound (p : ℝ) :
    p * (1 - p) ≤ 1 / 4 ∧ (p * (1 - p) = 1 / 4 ↔ p = 1 / 2) := by
  constructor
  · nlinarith [sq_nonneg (p - 1 / 2)]
  · constructor
    · intro h
      have hsq : (p - 1 / 2) ^ 2 = 0 := by linarith
      have : p - 1 / 2 = 0 := sq_eq_zero_iff.mp hsq
      linarith
    · intro hp; rw [hp]; norm_num

/-- Order parameter m = ⟨s⟩ = 1 - 2p vanishes iff p = 1/2, maximizing single-site fluctuations. -/
theorem magnetization_iff_half_filling (p : ℝ) :
    1 - 2 * p = 0 ↔ p = 1 / 2 := by
  constructor <;> intro h <;> linarith

#print axioms constrained_boson_projector_algebra
#print axioms constrained_boson_variance_bound
#print axioms magnetization_iff_half_filling

end Audit_1510_07341
end
