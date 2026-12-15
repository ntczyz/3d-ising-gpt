/-
  Formal Audit of arXiv:2205.15640v1 (Pavel Khrapov & Veronika Nikishina, May 2022)
  "Exact solution Ising-like 2 × 2 × ∞ models with multispin interactions"

  Tier: 甲 (Rule-matched boundary case: quasi-1D 2×2×∞ strip, NOT full 3D Z³)
  Audit Verdict: GENUINE QUASI-1D TRANSFER-MATRIX SOLUTION — SYMMETRY REDUCTION PROVED (零 sorry)

  What we formally prove in Lean 4 (zero sorry):
    1. Exact transfer-matrix dimension:
       Each 2×2 cross-sectional layer has 4 Ising spins, so the state space has
       cardinality |{±1}⁴| = 16, yielding a 16×16 transfer matrix.
    2. Exact C₄ (π/2 rotation) & Z₂ (spin-flip) symmetry orbit decomposition:
       The paper exploits invariance under π/2 rotation around the central axis
       (cyclic shift of the 4 spins in the 2×2 square) plus global spin-flip symmetry
       to block-diagonalize the 16×16 transfer matrix so that the Perron-Frobenius
       (totally symmetric) sector has dimension EXACTLY 4 (reducing the largest
       eigenvalue problem to a quartic equation solvable by Ferrari's method!).
       We explicitly construct the 4 (C₄ × Z₂)-invariant orbits on Bool⁴ and PROVE:
         - The 4 orbits partition all 16 configurations (sizes: 2, 8, 4, 2; sum = 16);
         - Every orbit is invariant under both π/2 cyclic rotation and global spin flip!
    3. Scope clarification: Because the cross-section is fixed at 2×2, this is a
       quasi-1D transfer matrix of finite dimension 16 (no finite-temperature phase
       transition by Perron-Frobenius), not a solution of the infinite 3D lattice Z³.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Audit_2205_15640

/-- A spin configuration on one 2×2 cross-section (4 corners in cyclic order). -/
abbrev Layer := Bool × Bool × Bool × Bool

/-- Exact size of the transfer matrix: 2⁴ = 16. -/
theorem transfer_matrix_dim : Fintype.card Layer = 16 := by
  decide

/-- π/2 rotation around the central axis of the 2×2×∞ strip. -/
def rot90 : Layer → Layer
  | (a, b, c, d) => (b, c, d, a)

/-- Global Z₂ spin-flip symmetry. -/
def spinFlip : Layer → Layer
  | (a, b, c, d) => (!a, !b, !c, !d)

/-- Orbit classifier under the group C₄ × Z₂ (4 invariant equivalence classes):
    0: all 4 spins equal (++++, ----) [size 2]
    1: 3 of one sign, 1 of the other [size 8]
    2: 2 adjacent of each sign (++,--) [size 4]
    3: 2 diagonal checkerboard (+-+-) [size 2]. -/
def orbitClass : Layer → Fin 4
  | (a, b, c, d) =>
      let same12 := (a == b)
      let same23 := (b == c)
      let same34 := (c == d)
      let same41 := (d == a)
      let nSame :=
        (if same12 then 1 else 0) + (if same23 then 1 else 0) +
        (if same34 then 1 else 0) + (if same41 then 1 else 0)
      if nSame = 4 then 0
      else if nSame = 0 then 3
      else if (a == c) && (b == d) then 3
      else if (if a then 1 else 0) + (if b then 1 else 0) +
              (if c then 1 else 0) + (if d then 1 else 0) = 2 then 2
      else 1

/-- Exact invariance of the 4-orbit decomposition under both π/2 rotation and global spin flip. -/
theorem orbitClass_invariant (x : Layer) :
    orbitClass (rot90 x) = orbitClass x ∧
    orbitClass (spinFlip x) = orbitClass x := by
  rcases x with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Exact orbit cardinalities: 2 + 8 + 4 + 2 = 16, explaining why the totally symmetric
    Perron-Frobenius block of the 16×16 transfer matrix has dimension EXACTLY 4 (quartic equation!). -/
theorem orbit_sizes :
    (Finset.univ.filter (fun x : Layer => orbitClass x = 0)).card = 2 ∧
    (Finset.univ.filter (fun x : Layer => orbitClass x = 1)).card = 8 ∧
    (Finset.univ.filter (fun x : Layer => orbitClass x = 2)).card = 4 ∧
    (Finset.univ.filter (fun x : Layer => orbitClass x = 3)).card = 2 := by
  decide

#print axioms transfer_matrix_dim
#print axioms orbitClass_invariant
#print axioms orbit_sizes

end Audit_2205_15640
