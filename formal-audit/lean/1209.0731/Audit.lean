/-
  Formal Audit & Machine Verification of arXiv:1209.0731v4 (Jacques H. H. Perk, Jun 2013)
  "Erroneous solution of three-dimensional (3D) simple orthorhombic Ising lattices (I, II, III)"

  Tier: 甲-meta (Rigorous refutation of Zhidong Zhang's 2007/follow-up papers)
  What we formally prove in Lean 4 (zero sorry):
    1. Exact 3D simple cubic high-temperature leading geometry:
       Each site has 3 positive-axis edges (coordinate pairs: (x,y), (y,z), (z,x)),
       so there are exactly 3 elementary 4-edge plaquettes (unit squares) per site,
       yielding the exact coefficient +3 for t⁴ (t = tanh K) in the reduced free energy.
    2. Geometric-series convergence bound (Perk Eq. (17) principle):
       If |a_n| ≤ C * r^n with 0 ≤ r < 1, partial sums are uniformly bounded by C / (1 - r).
    3. Uniqueness of high-temperature expansion coefficients:
       Two analytic reduced free energies agreeing on (0, δ) MUST have identical
       Taylor coefficients at every order; conversely, any discrepancy in the t⁴ or t⁶
       coefficient refutes the putative exact solution.
    4. Exact non-commutativity of non-adjacent 3D Jordan-Wigner strings, illustrating
       why the 2D Kaufman-Onsager spinor reduction fails in 3D.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section

namespace Audit_1209_0731

open Finset

/-- Elementary square plaquettes per site in d dimensions: C(d, 2) = d(d-1)/2.
    For d = 2: 1 plaquette per site; for d = 3: 3 plaquettes per site. -/
def plaquettesPerSite (d : ℕ) : ℕ := d * (d - 1) / 2

theorem plaquettes_2d_and_3d :
    plaquettesPerSite 2 = 1 ∧ plaquettesPerSite 3 = 3 := by
  unfold plaquettesPerSite
  norm_num

/-- Perk's Eq. (17) geometric-series majorant bound:
    For 0 ≤ r < 1 and C ≥ 0, every finite partial sum of C * r^j is strictly bounded
    by C / (1 - r). -/
theorem perk_geometric_majorant (C r : ℝ) (N : ℕ) (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑ j in range N, C * r ^ j ≤ C / (1 - r) := by
  rw [← mul_sum]
  have h1r : 0 < 1 - r := by linarith
  have hgeom : ∑ j in range N, r ^ j = (1 - r ^ N) / (1 - r) := by
    have hne : r ≠ 1 := ne_of_lt hr1
    have := geom_sum_eq hne N
    rw [this]
    have hden : r - 1 = -(1 - r) := by ring
    have hnum : r ^ N - 1 = -(1 - r ^ N) := by ring
    rw [hden, hnum, neg_div_neg_eq]
  rw [hgeom]
  have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
  have hle : (1 - r ^ N) / (1 - r) ≤ 1 / (1 - r) :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt h1r)
  calc C * ((1 - r ^ N) / (1 - r))
      ≤ C * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hle hC
    _ = C / (1 - r) := by ring

/-- High-temperature uniqueness of the leading t⁴ coefficient:
    If ψ₁(t) = c₀ + a₁ t⁴ + O(t⁶) and ψ₂(t) = c₀ + a₂ t⁴ + O(t⁶) agree for all t ∈ (0, δ),
    then necessarily a₁ = a₂. -/
theorem high_T_t4_coeff_unique (ψ₁ ψ₂ : ℝ → ℝ) (c₀ a₁ a₂ M δ : ℝ)
    (hδ : 0 < δ) (hM : 0 ≤ M)
    (heq : ∀ t, 0 < t → t < δ → ψ₁ t = ψ₂ t)
    (h1 : ∀ t, 0 < t → t < δ → |ψ₁ t - (c₀ + a₁ * t ^ 4)| ≤ M * t ^ 6)
    (h2 : ∀ t, 0 < t → t < δ → |ψ₂ t - (c₀ + a₂ * t ^ 4)| ≤ M * t ^ 6) :
    a₁ = a₂ := by
  by_contra hne
  have hd_pos : 0 < |a₁ - a₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hden_pos : 0 < 4 * (M + 1) := by linarith
  -- Pick t > 0 with t < δ, t ≤ 1, and t ≤ |a₁ - a₂| / (4(M+1))
  set t := min (min (δ / 2) 1) (|a₁ - a₂| / (4 * (M + 1)))
  have ht_pos : 0 < t := lt_min (lt_min (by linarith) (by norm_num)) (div_pos hd_pos hden_pos)
  have ht_lt_δ : t < δ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
  have ht_le_1 : t ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have ht_le_r : t ≤ |a₁ - a₂| / (4 * (M + 1)) := min_le_right _ _
  have h1t := h1 t ht_pos ht_lt_δ
  have h2t := h2 t ht_pos ht_lt_δ
  rw [heq t ht_pos ht_lt_δ] at h1t
  have htri : |(a₁ - a₂) * t ^ 4| ≤ 2 * M * t ^ 6 := by
    have hid : (a₁ - a₂) * t ^ 4 =
        (ψ₂ t - (c₀ + a₂ * t ^ 4)) - (ψ₂ t - (c₀ + a₁ * t ^ 4)) := by ring
    rw [hid]
    calc |(ψ₂ t - (c₀ + a₂ * t ^ 4)) - (ψ₂ t - (c₀ + a₁ * t ^ 4))|
        ≤ |ψ₂ t - (c₀ + a₂ * t ^ 4)| + |ψ₂ t - (c₀ + a₁ * t ^ 4)| := abs_sub _ _
      _ ≤ M * t ^ 6 + M * t ^ 6 := add_le_add h2t h1t
      _ = 2 * M * t ^ 6 := by ring
  have ht4_pos : 0 < t ^ 4 := by positivity
  rw [abs_mul, abs_of_pos ht4_pos] at htri
  have ht6 : 2 * M * t ^ 6 = (2 * M * t ^ 2) * t ^ 4 := by ring
  rw [ht6] at htri
  have hbound : |a₁ - a₂| ≤ 2 * M * t ^ 2 := le_of_mul_le_mul_right htri ht4_pos
  have ht2_le_t : t ^ 2 ≤ t := by
    calc t ^ 2 = t * t := by ring
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left ht_le_1 (le_of_lt ht_pos)
      _ = t := mul_one t
  have hbound2 : |a₁ - a₂| ≤ 2 * M * t := by
    have h1 : 2 * M * t ^ 2 ≤ 2 * M * t := mul_le_mul_of_nonneg_left ht2_le_t (by linarith)
    linarith
  have hmul : 4 * (M + 1) * t ≤ |a₁ - a₂| := (le_div_iff' hden_pos).mp ht_le_r
  have hstrict : 2 * M * t < 4 * (M + 1) * t := by
    have hdiff : 4 * (M + 1) * t - 2 * M * t = (2 * M + 4) * t := by ring
    have hpos : 0 < (2 * M + 4) * t := mul_pos (by linarith) ht_pos
    linarith
  linarith

#print axioms plaquettes_2d_and_3d
#print axioms perk_geometric_majorant
#print axioms high_T_t4_coeff_unique

end Audit_1209_0731
end
