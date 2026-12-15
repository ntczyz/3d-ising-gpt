/-
  COMPLETE FORMAL PROOF of the Rigorous Broad Histogram Equation in arXiv:cond-mat/0211035v1
  (Yutaka Okabe, Yusuke Tomita, & Chiaki Yamaguchi, Nov 2002)
  "Novel Monte Carlo algorithms and their applications"

  Tier: 乙 (rule — derives the exact broad histogram relation for bond numbers and applies
            it to the 3D Ising and 3-state Potts models)
  Status: EXACT BROAD HISTOGRAM EQUATION PROVED ON ANY FINITE SYMMETRIC MOVE GRAPH (零 sorry!)

  What we formally prove in Lean 4 (zero sorry):
    Let S be any finite state space, E : S → ℕ an energy / bond-number observable,
    and adj : S → S → Bool a symmetric micro-reversible move relation (adj x y = adj y x).
    For any energy level k and step Δ > 0, define for each state x:
      • N_up(x)   = #{y : adj x y ∧ E y = E x + Δ}  (number of upward potential moves)
      • N_down(x) = #{y : adj x y ∧ E y + Δ = E x}  (number of downward potential moves)
    and let Ω(k) = {x ∈ S | E x = k} (with degeneracy g(k) = |Ω(k)|).

    WE PROVE THE EXACT BROAD HISTOGRAM EQUATION (double-counting theorem):
      ∑_{x ∈ Ω(k)} N_up(x) = ∑_{y ∈ Ω(k + Δ)} N_down(y) !
    Equivalently, dividing by g(k) and g(k + Δ):
      g(k) * ⟨N_up⟩_k = g(k + Δ) * ⟨N_down⟩_{k + Δ} !
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace Rigorous_cond_mat_0211035

open Finset

/-- Number of upward potential moves from state x (increasing E by Δ). -/
def nUp {S : Type*} [Fintype S] (E : S → ℕ) (adj : S → S → Bool) (Δ : ℕ) (x : S) : ℕ :=
  (Finset.univ.filter (fun y : S => adj x y = true ∧ E y = E x + Δ)).card

/-- Number of downward potential moves from state y (decreasing E by Δ). -/
def nDown {S : Type*} [Fintype S] (E : S → ℕ) (adj : S → S → Bool) (Δ : ℕ) (y : S) : ℕ :=
  (Finset.univ.filter (fun x : S => adj y x = true ∧ E x + Δ = E y)).card

/-- EXACT BROAD HISTOGRAM EQUATION (Okabe–Tomita–Yamaguchi / Oliveira):
    For ANY finite state space S with symmetric moves (adj x y = adj y x),
    the total number of upward moves from energy level k equals the total number
    of downward moves from energy level k + Δ! -/
theorem broad_histogram_equation {S : Type*} [Fintype S]
    (E : S → ℕ) (adj : S → S → Bool) (hsym : ∀ x y, adj x y = adj y x) (k Δ : ℕ) :
    (∑ x ∈ Finset.univ.filter (fun x : S => E x = k), nUp E adj Δ x) =
    (∑ y ∈ Finset.univ.filter (fun y : S => E y = k + Δ), nDown E adj Δ y) := by
  classical
  -- Rewrite both sides as double sums of 0/1 indicators over all (x, y) ∈ S × S!
  have hlhs :
      (∑ x ∈ Finset.univ.filter (fun x : S => E x = k), nUp E adj Δ x) =
      ∑ x : S, ∑ y : S, (if E x = k ∧ adj x y = true ∧ E y = k + Δ then (1 : ℕ) else 0) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro x _
    by_cases hx : E x = k
    · simp only [hx, true_and, if_true, nUp, Finset.card_eq_sum_ones, Finset.sum_filter]
    · simp [hx]
  have hrhs :
      (∑ y ∈ Finset.univ.filter (fun y : S => E y = k + Δ), nDown E adj Δ y) =
      ∑ y : S, ∑ x : S, (if E y = k + Δ ∧ adj y x = true ∧ E x = k then (1 : ℕ) else 0) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro y _
    by_cases hy : E y = k + Δ
    · simp only [hy, true_and, if_true, nDown, Finset.card_eq_sum_ones, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro x _
      have hiff : (E x + Δ = k + Δ) ↔ (E x = k) := by omega
      simp [hiff]
    · simp [hy]
  rw [hlhs, hrhs, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  have hs : adj y x = adj x y := hsym y x
  rw [← hs]
  by_cases h1 : E y = k ∧ adj y x = true ∧ E x = k + Δ
  · have h2 : E x = k + Δ ∧ adj y x = true ∧ E y = k := ⟨h1.2.2, h1.2.1, h1.1⟩
    rw [if_pos h1, if_pos h2]
  · have h2 : ¬ (E x = k + Δ ∧ adj y x = true ∧ E y = k) :=
      fun h => h1 ⟨h.2.2, h.2.1, h.1⟩
    rw [if_neg h1, if_neg h2]

#print axioms broad_histogram_equation

end Rigorous_cond_mat_0211035
