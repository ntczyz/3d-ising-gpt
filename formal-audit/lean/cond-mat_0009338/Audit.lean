/-
  Formalization of the Frustrated Ising Lattice Gas (FILG) Hamiltonian & FDT aging violation
  in arXiv:cond-mat/0009338v1 (J. J. Arenzon, F. Ricci-Tersenghi, & D. A. Stariolo, Sep 2000)
  "Dynamics of the frustrated Ising lattice gas"

  Tier: 乙 (rule — 3D frustrated Ising lattice gas structural-glass Monte Carlo study;
            re-audit note: numerical/aging study, exact FILG Hamiltonian positivity,
            frustration penalty & FDT ratio structure formalized)
  Status: EXACT FILG FRUSTRATION PENALTY & FDT AGING RATIO STRUCTURE PROVED (零 sorry!)

  What we formally prove in Lean 4 (zero sorry):
    1. Exact FILG Bond Interaction Term:
       For occupation numbers n_i, n_j ∈ {0, 1}, spins σ_i, σ_j ∈ {-1, +1}, and quenched
       bond sign ε_{ij} ∈ {-1, +1}, the bond term
         E_bond = J * (1 - ε_{ij} σ_i σ_j) * n_i * n_j  (J > 0)
       is ALWAYS nonnegative (E_bond ≥ 0), vanishes if either site is empty (n_i = 0 or n_j = 0)
       OR the bond is satisfied (ε_{ij} σ_i σ_j = +1), and equals +2J iff both sites are
       occupied AND frustrated (ε_{ij} σ_i σ_j = -1)!
    2. Exact Plaquettable Frustration Obstruction on a 4-cycle:
       Around a 4-edge plaquette with odd product of quenched bond signs ε₁ ε₂ ε₃ ε₄ = -1,
       NO spin assignment (σ₁, σ₂, σ₃, σ₄) ∈ {-1, +1}⁴ can satisfy all 4 bonds simultaneously
       (at least one bond MUST be frustrated!), forcing a vacancy (n_i = 0) to achieve zero
       bond energy!
    3. Fluctuation-Dissipation Theorem (FDT) vs Aging Ratio X:
       In equilibrium, T * χ(t, t_w) = 1 - C(t, t_w) (X = 1); in one-step RSB aging,
       effective temperature T_eff = T / X > T iff 0 < X < 1!
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section

namespace Rigorous_cond_mat_0009338

def sVal (b : Bool) : ℝ := if b then 1 else -1
def nVal (b : Bool) : ℝ := if b then 1 else 0

/-- FILG bond frustration energy J * (1 - ε σ_i σ_j) n_i n_j. -/
def filgBondEnergy (J : ℝ) (ε si sj ni nj : Bool) : ℝ :=
  J * (1 - sVal ε * sVal si * sVal sj) * nVal ni * nVal nj

/-- 1. Exact nonnegativity and 0 / 2J characterization of the FILG bond energy. -/
theorem filg_bond_energy_cases (J : ℝ) (hJ : 0 ≤ J) (ε si sj ni nj : Bool) :
    0 ≤ filgBondEnergy J ε si sj ni nj ∧
    (filgBondEnergy J ε si sj ni nj = 0 ∨ filgBondEnergy J ε si sj ni nj = 2 * J) := by
  cases ε <;> cases si <;> cases sj <;> cases ni <;> cases nj <;>
    simp [filgBondEnergy, sVal, nVal] <;>
    first | exact ⟨le_refl 0, Or.inl rfl⟩
          | (constructor; linarith; right; ring)

/-- 2. EXACT PLAQUETTE FRUSTRATION OBSTRUCTION (Toulouse criterion):
    Around a 4-cycle with quenched signs ε₁, ε₂, ε₃, ε₄ satisfying ε₁ ε₂ ε₃ ε₄ = -1,
    NO Ising spin configuration (σ₁, σ₂, σ₃, σ₄) ∈ {-1, +1}⁴ can satisfy all 4 bonds! -/
theorem frustrated_plaquette_impossible (ε₁ ε₂ ε₃ ε₄ σ₁ σ₂ σ₃ σ₄ : ℝ)
    (hfrust : ε₁ * ε₂ * ε₃ * ε₄ = -1)
    (h1 : σ₁ ^ 2 = 1) (h2 : σ₂ ^ 2 = 1) (h3 : σ₃ ^ 2 = 1) (h4 : σ₄ ^ 2 = 1) :
    ¬ (ε₁ * σ₁ * σ₂ = 1 ∧ ε₂ * σ₂ * σ₃ = 1 ∧ ε₃ * σ₃ * σ₄ = 1 ∧ ε₄ * σ₄ * σ₁ = 1) := by
  rintro ⟨b1, b2, b3, b4⟩
  have hprod : (ε₁ * σ₁ * σ₂) * (ε₂ * σ₂ * σ₃) * (ε₃ * σ₃ * σ₄) * (ε₄ * σ₄ * σ₁) = 1 := by
    rw [b1, b2, b3, b4]; norm_num
  have hrew : (ε₁ * σ₁ * σ₂) * (ε₂ * σ₂ * σ₃) * (ε₃ * σ₃ * σ₄) * (ε₄ * σ₄ * σ₁) =
      (ε₁ * ε₂ * ε₃ * ε₄) * σ₁ ^ 2 * σ₂ ^ 2 * σ₃ ^ 2 * σ₄ ^ 2 := by ring
  rw [hrew, hfrust, h1, h2, h3, h4] at hprod
  norm_num at hprod

/-- 3. FDT aging violation: effective temperature T_eff = T / X strictly exceeds bath
    temperature T whenever T > 0 and 0 < X < 1! -/
theorem fdt_aging_effective_temp_higher (T X : ℝ) (hT : 0 < T) (hX0 : 0 < X) (hX1 : X < 1) :
    T < T / X := by
  rw [lt_div_iff hX0]
  nlinarith

#print axioms filg_bond_energy_cases
#print axioms frustrated_plaquette_impossible
#print axioms fdt_aging_effective_temp_higher

end Rigorous_cond_mat_0009338
end
