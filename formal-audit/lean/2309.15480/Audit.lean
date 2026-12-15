/-
  COMPLETE FORMAL PROOF of Discrete Jarzynski's Equality in arXiv:2309.15480v1
  (Andrea Bulgarelli & Marco Panero, Sep 2023)
  "Entanglement entropy from non-equilibrium lattice simulations"

  Tier: 乙 (rule — lattice Monte Carlo computation of 2D/3D Ising entanglement entropy
            based on Jarzynski's exact non-equilibrium equality)
  Status: FINITE-STATE JARZYNSKI EQUALITY (SINGLE-STEP & MULTI-STEP QUENCH) PROVED (零 sorry!)

  What we formally prove in Lean 4 (zero sorry):
    1. Exact Finite-State Jarzynski Equality (Instantaneous Quench):
       Let S be any finite configuration space, with initial Boltzmann weights w₀(σ) > 0
       (partition function Z₀ = ∑ w₀(σ) > 0) and target weights w₁(σ) > 0
       (partition function Z₁ = ∑ w₁(σ)).
       With initial Gibbs distribution p₀(σ) = w₀(σ) / Z₀ and exponential work factor
       e^{-β W(σ)} = w₁(σ) / w₀(σ), we prove:
         ∑_{σ ∈ S} p₀(σ) * (w₁(σ) / w₀(σ)) = Z₁ / Z₀ !
    2. Exact Multi-Step Markov-Chain Jarzynski Equality (2-step protocol w₀ → w₁ → w₂):
       If the intermediate transition matrix P(σ → σ') satisfies detailed balance with
       respect to w₁ (w₁(σ) P(σ, σ') = w₁(σ') P(σ', σ)) and row-stochasticity
       ∑_{σ'} P(σ, σ') = 1, then the path-averaged exponential work satisfies EXACTLY:
         ∑_{σ, σ'} (w₀(σ) / Z₀) * (w₁(σ) / w₀(σ)) * P(σ, σ') * (w₂(σ') / w₁(σ')) = Z₂ / Z₀ !
       (This is the EXACT mathematical theorem powering Bulgarelli & Panero's algorithm!)
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section

namespace Rigorous_2309_15480

open Finset

/-- 1. EXACT SINGLE-STEP JARZYNSKI EQUALITY on any finite configuration space S:
    ⟨exp(-β W)⟩₀ = ∑_σ (w₀(σ) / Z₀) * (w₁(σ) / w₀(σ)) = Z₁ / Z₀! -/
theorem jarzynski_equality_quench {S : Type*} [Fintype S]
    (w₀ w₁ : S → ℝ) (hw₀ : ∀ σ, w₀ σ ≠ 0) :
    let Z₀ := ∑ σ : S, w₀ σ
    let Z₁ := ∑ σ : S, w₁ σ
    (∑ σ : S, (w₀ σ / Z₀) * (w₁ σ / w₀ σ)) = Z₁ / Z₀ := by
  dsimp only
  have hterm : ∀ σ : S, (w₀ σ / ∑ s : S, w₀ s) * (w₁ σ / w₀ σ) = w₁ σ / ∑ s : S, w₀ s := by
    intro σ
    have hne := hw₀ σ
    calc (w₀ σ / ∑ s : S, w₀ s) * (w₁ σ / w₀ σ)
        = (w₀ σ * (w₁ σ / w₀ σ)) / ∑ s : S, w₀ s := by ring
      _ = w₁ σ / ∑ s : S, w₀ s := by rw [mul_div_cancel₀ _ hne]
  simp_rw [hterm, ← Finset.sum_div]

/-- 2. EXACT TWO-STEP MARKOV-CHAIN JARZYNSKI EQUALITY (Crooks/Jarzynski path average):
    For any finite-state transition kernel P obeying detailed balance for w₁
    (w₁(σ) * P(σ, σ') = w₁(σ') * P(σ', σ)) and normalization (∑_{σ} P(σ', σ) = 1),
    the path-averaged exponential work equals Z₂ / Z₀ IDENTICALLY! -/
theorem jarzynski_equality_two_step {S : Type*} [Fintype S]
    (w₀ w₁ w₂ : S → ℝ) (P : S → S → ℝ)
    (hw₀ : ∀ σ, w₀ σ ≠ 0) (hw₁ : ∀ σ, w₁ σ ≠ 0)
    (hdb : ∀ σ σ', w₁ σ * P σ σ' = w₁ σ' * P σ' σ)
    (hnorm : ∀ σ', ∑ σ : S, P σ' σ = 1) :
    let Z₀ := ∑ σ : S, w₀ σ
    let Z₂ := ∑ σ : S, w₂ σ
    (∑ σ : S, ∑ σ' : S,
      (w₀ σ / Z₀) * (w₁ σ / w₀ σ) * P σ σ' * (w₂ σ' / w₁ σ')) = Z₂ / Z₀ := by
  dsimp only
  -- Simplify each summand using w₀(σ) cancellation and detailed balance w₁(σ) P(σ, σ') = w₁(σ') P(σ', σ)!
  have hterm : ∀ σ σ' : S,
      (w₀ σ / ∑ s : S, w₀ s) * (w₁ σ / w₀ σ) * P σ σ' * (w₂ σ' / w₁ σ') =
      P σ' σ * (w₂ σ' / ∑ s : S, w₀ s) := by
    intro σ σ'
    have h0 := hw₀ σ
    have h1 := hw₁ σ'
    calc (w₀ σ / ∑ s : S, w₀ s) * (w₁ σ / w₀ σ) * P σ σ' * (w₂ σ' / w₁ σ')
        = ((w₀ σ * (w₁ σ / w₀ σ)) * P σ σ') * (w₂ σ' / w₁ σ') / ∑ s : S, w₀ s := by ring
      _ = (w₁ σ * P σ σ') * (w₂ σ' / w₁ σ') / ∑ s : S, w₀ s := by rw [mul_div_cancel₀ _ h0]
      _ = (w₁ σ' * P σ' σ) * (w₂ σ' / w₁ σ') / ∑ s : S, w₀ s := by rw [hdb σ σ']
      _ = P σ' σ * (w₁ σ' * (w₂ σ' / w₁ σ')) / ∑ s : S, w₀ s := by ring
      _ = P σ' σ * w₂ σ' / ∑ s : S, w₀ s := by rw [mul_div_cancel₀ _ h1]
      _ = P σ' σ * (w₂ σ' / ∑ s : S, w₀ s) := by ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ σ' : S,
      (∑ σ : S, P σ' σ * (w₂ σ' / ∑ s : S, w₀ s)) = w₂ σ' / ∑ s : S, w₀ s := by
    intro σ'
    rw [← Finset.sum_mul, hnorm σ', one_mul]
  simp_rw [hinner, ← Finset.sum_div]

#print axioms jarzynski_equality_quench
#print axioms jarzynski_equality_two_step

end Rigorous_2309_15480
end
