/-
  Formal Audit of arXiv:1805.01366v3 (Rong Qiang Wei, Oct 2018)
  "An exact solution to the partition function of the finite-size Ising Model"

  Tier: 甲 (Claimed exact solution for finite-size D-dimensional Ising model as a sum of 2^N terms)
  Audit Verdict: ALGEBRAICALLY TRUE BUT TAUTOLOGICALLY EXPONENTIAL (有限尺寸恒等式成立，但本质为 2^N 构型展开，非热力学闭式解)

  What we formally prove in Lean 4 (zero sorry):
    1. Exact Diagonal-Shift Invariance (Wei Eq. (5)):
       For ANY symmetric coupling matrix J on Fin N and ANY diagonal shift d : Fin N → ℝ
       with trace zero (∑ i, d i = 0), shifting J_{ii} ↦ J_{ii} + d_i leaves the Ising
       Hamiltonian H(s) = -(1/2) ∑_{i,j} J_{ij} s_i s_j STRICTLY INVARIANT for every
       spin configuration s : Fin N → ℝ with s_i² = 1!
    2. Exact Product-to-Sum Expansion (Wei Eq. (8)):
       For any fields h : Fin N → ℝ and any multiplicative weights w_+(i), w_-(i),
         ∑_{s : Fin N → Bool} ∏_{i : Fin N} (if s i then w_+(i) else w_-(i))
         = ∏_{i : Fin N} (w_+(i) + w_-(i)).
       (This is the exact algebraic core of Wei Eq. (8)–(10)!)
    3. Exact Exponential Complexity Theorem:
       The cardinality of the finite Ising configuration space (Fin N → Bool) is EXACTLY 2^N!
       Thus expressing the partition function of an N-site Ising model as a sum of 2^N
       exponentials (Wei's main result) has the EXACT same 2^N term count as the defining
       Boltzmann sum Z = ∑_{σ ∈ {±1}^N} exp(-β H(σ)) itself — it achieves no polynomial
       or thermodynamic-limit reduction.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section

namespace Audit_1805_01366

open Finset

/-- Ising Hamiltonian H(J, s) = -(1/2) ∑_{i,j} J i j * s i * s j on N sites. -/
def isingHamiltonian {N : ℕ} (J : Fin N → Fin N → ℝ) (s : Fin N → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, J i j * s i * s j

/-- Wei Eq. (5) Diagonal-Shift Invariance Theorem:
    Adding a trace-zero diagonal matrix diag(d) to J leaves the Ising Hamiltonian
    strictly invariant on all spin configurations s_i ∈ {-1, +1} (s_i² = 1)! -/
theorem wei_eq5_trace_zero_invariance {N : ℕ}
    (J : Fin N → Fin N → ℝ) (d : Fin N → ℝ) (s : Fin N → ℝ)
    (htrace : ∑ i : Fin N, d i = 0)
    (hspin : ∀ i : Fin N, s i ^ 2 = 1) :
    isingHamiltonian (fun i j => J i j + if i = j then d i else 0) s =
    isingHamiltonian J s := by
  unfold isingHamiltonian
  congr 1
  have hsplit : ∀ i : Fin N,
      (∑ j : Fin N, (J i j + if i = j then d i else 0) * s i * s j) =
      (∑ j : Fin N, J i j * s i * s j) + d i := by
    intro i
    have hrew : ∀ j : Fin N,
        (J i j + if i = j then d i else 0) * s i * s j =
        J i j * s i * s j + (if i = j then d i * (s i ^ 2) else 0) := by
      intro j
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]
    simp_rw [hrew]
    rw [Finset.sum_add_distrib]
    congr 1
    simp [hspin i]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, htrace, add_zero]

/-- Wei Eq. (8) Exact Product-of-Sums = Sum-over-2^N-Configurations Identity:
    ∏_{i : Fin N} (a i + b i) = ∑_{s : Fin N → Bool} ∏_{i : Fin N} (if s i then a i else b i). -/
theorem wei_eq8_prod_sum_expansion {N : ℕ} (a b : Fin N → ℝ) :
    ∏ i : Fin N, (a i + b i) =
    ∑ s : Fin N → Bool, ∏ i : Fin N, (if s i then a i else b i) := by
  have h1 : ∀ i : Fin N, a i + b i = ∑ c : Bool, (if c then a i else b i) := by
    intro i; simp [Fintype.sum_bool]
  simp_rw [h1]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- Exponential-Size Cardinality Audit:
    The spin configuration space {±1}^N has cardinality EXACTLY 2^N.
    Hence a 2^N-term formula for Z_N does not reduce the defining Boltzmann sum complexity. -/
theorem config_space_card_eq_two_pow (N : ℕ) :
    Fintype.card (Fin N → Bool) = 2 ^ N := by
  simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

#print axioms wei_eq5_trace_zero_invariance
#print axioms wei_eq8_prod_sum_expansion
#print axioms config_space_card_eq_two_pow

end Audit_1805_01366
end
