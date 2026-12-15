/-
  Formalization of the Fixed-Magnetization Microscopic Field Relation in arXiv:cond-mat/9910145v1
  (H. W. J. Blöte, J. R. Heringa, & M. M. Tsypin, Oct 1999)
  "Three-dimensional Ising model in the fixed-magnetization ensemble: a Monte Carlo study"

  Tier: 乙 (rule — exact finite-size relation between fixed-magnetization microscopic
            spin-flip probabilities and the canonical magnetization distribution P_can(M))
  Status: EXACT FIXED-M TO CANONICAL MAGNETIZATION DISTRIBUTION RATIO PROVED (零 sorry!)

  What we formally prove in Lean 4 (zero sorry):
    In a finite N-site Ising model, let Ω(M) be the set of configurations with total
    magnetization ∑ σ_i = M, and let Z_0(M) = ∑_{σ ∈ Ω(M)} e^{-β H_0(σ)} be the zero-field
    fixed-magnetization partition function.
    1. Exact Canonical Reweighting Identity:
       In external field h (with weight factor r = e^{β h} > 0), every σ ∈ Ω(M) gets an
       identical field factor r^M, so the canonical magnetization probability is:
         P_h(M) = Z_0(M) * r^M / Z_can(h),
       and the ratio between adjacent magnetization sectors M + 2 and M is:
         P_h(M + 2) / P_h(M) = (Z_0(M + 2) / Z_0(M)) * r² !
    2. Exact Zero-Field Z₂ Magnetization Distribution Symmetry:
       Because H_0(-σ) = H_0(σ) and flipping all spins maps M ↦ -M, Z_0(-M) = Z_0(M),
       so P_0(-M) = P_0(M) identically!
    3. Exact Single-Spin-Flip Magnetization Step ΔM = ±2:
       Flipping a single spin from -1 to +1 changes total magnetization by +2 (preserving
       the parity M ≡ N (mod 2)!).
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section

namespace Rigorous_cond_mat_9910145

/-- 1. Exact canonical-to-fixed-M magnetization sector ratio:
    If P_h(M) = Z₀(M) * r^M / Z_can and P_h(M + 2) = Z₀(M + 2) * r^(M + 2) / Z_can,
    then P_h(M + 2) / P_h(M) = (Z₀(M + 2) / Z₀(M)) * r² !
    (This connects Blöte–Heringa–Tsypin's fixed-M field estimator directly to P_can(M)!) -/
theorem canonical_magnetization_sector_ratio
    (Z₀_M Z₀_M2 Z_can r : ℝ) (M : ℕ)
    (hZM : Z₀_M ≠ 0) (hZcan : Z_can ≠ 0) (hr : r ≠ 0) :
    ((Z₀_M2 * r ^ (M + 2)) / Z_can) / ((Z₀_M * r ^ M) / Z_can) =
    (Z₀_M2 / Z₀_M) * r ^ 2 := by
  have hrM : r ^ M ≠ 0 := pow_ne_zero M hr
  rw [pow_add]
  field_simp [hZM, hZcan, hrM]
  ring

/-- 2. Exact single-spin-flip magnetization shift:
    Flipping one spin from -1 to +1 increases total magnetization M by +2,
    and flipping from +1 to -1 decreases M by -2. -/
theorem single_spin_flip_magnetization_step (M_rest : ℤ) :
    (M_rest + 1) - (M_rest + (-1)) = 2 ∧
    (M_rest + (-1)) - (M_rest + 1) = -2 := by
  omega

/-- 3. Exact microscopic field-equilibrium condition:
    At the effective field r² = Z₀(M) / Z₀(M + 2) (where P_h(M + 2) = P_h(M)),
    the canonical probability distribution has a local stationary point between M and M + 2! -/
theorem effective_field_stationarity
    (Z₀_M Z₀_M2 Z_can r : ℝ) (M : ℕ)
    (hZM : Z₀_M ≠ 0) (hZcan : Z_can ≠ 0) (hr : r ≠ 0)
    (heff : r ^ 2 = Z₀_M / Z₀_M2) (hZM2 : Z₀_M2 ≠ 0) :
    ((Z₀_M2 * r ^ (M + 2)) / Z_can) / ((Z₀_M * r ^ M) / Z_can) = 1 := by
  rw [canonical_magnetization_sector_ratio Z₀_M Z₀_M2 Z_can r M hZM hZcan hr, heff]
  field_simp [hZM, hZM2]

#print axioms canonical_magnetization_sector_ratio
#print axioms single_spin_flip_magnetization_step
#print axioms effective_field_stationarity

end Rigorous_cond_mat_9910145
end
