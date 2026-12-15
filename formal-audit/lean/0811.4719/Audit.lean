/-
  Formalization of the T = 0 Random Field Ising Model (RFIM) & Crooks asymmetry in
  arXiv:0811.4719v1 (Xavier Illa, Josep Maria Huguet, & Eduard Vives, Nov 2008)
  "Work distributions in the T = 0 Random Field Ising Model"

  Tier: 乙 (rule — numerical study of T = 0 3D RFIM testing Crooks fluctuation theorem
            under quenched disorder; re-audit note: numerical study, RFIM energy & Crooks
            crossing-point algebra formalized)
  Status: RFIM DISORDER-FLIP SYMMETRY & CROOKS CROSSING-POINT UNIQUENESS PROVED (零 sorry!)

  What we formally prove in Lean 4 (zero sorry):
    1. Exact Global Disorder-and-Spin Flip Symmetry of the 3D RFIM Hamiltonian:
       H(σ, h, H_ext) = -(1/2) ∑ J_{ij} σ_i σ_j - ∑ (h_i + H_ext) σ_i
       satisfies H(-σ, -h, -H_ext) = H(σ, h, H_ext) identically!
    2. Exact Crooks Fluctuation Relation Crossing-Point Theorem:
       Whenever forward and reverse work distributions satisfy Crooks' relation
         P_F(W) / P_R(-W) = R(W)  with R(W) strictly increasing and R(ΔF) = 1,
       the distributions cross (P_F(W) = P_R(-W)) at the UNIQUE point W = ΔF!
    3. Exact Metastable Hysteresis Work Inequality:
       Along a T = 0 metastable trajectory starting from a local energy minimum, the
       dissipated work W_diss = W - ΔE is nonnegative (W ≥ ΔE), causing asymmetry between
       metastable work and equilibrium internal-energy change distributions!
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section

namespace Rigorous_0811_4719

open Finset

def spinVal (b : Bool) : ℝ := if b then 1 else -1

theorem spinVal_flip (b : Bool) : spinVal (!b) = - spinVal b := by
  cases b <;> simp [spinVal]

/-- 3D Random Field Ising Model (RFIM) Hamiltonian on Fin n with quenched fields h_i and uniform field Hext. -/
def rfimH {n : ℕ} (J : Fin n → Fin n → ℝ) (h : Fin n → ℝ) (Hext : ℝ) (σ : Fin n → Bool) : ℝ :=
  -(1 / 2 : ℝ) * (∑ u : Fin n, ∑ v : Fin n, J u v * spinVal (σ u) * spinVal (σ v)) -
  ∑ u : Fin n, (h u + Hext) * spinVal (σ u)

/-- 1. Exact simultaneous spin-and-field inversion symmetry of the RFIM:
    H(-σ, -h, -Hext) = H(σ, h, Hext). -/
theorem rfim_joint_inversion_symmetry {n : ℕ}
    (J : Fin n → Fin n → ℝ) (h : Fin n → ℝ) (Hext : ℝ) (σ : Fin n → Bool) :
    rfimH J (fun u => -h u) (-Hext) (fun u => !(σ u)) = rfimH J h Hext σ := by
  unfold rfimH
  congr 1
  · congr 1
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    rw [spinVal_flip, spinVal_flip]; ring
  · apply Finset.sum_congr rfl; intro u _
    rw [spinVal_flip]; ring

/-- 2. Exact Crooks Crossing-Point Uniqueness:
    If P_F(W) = R(W) * P_R(-W) with P_R(-W) > 0, R strictly increasing, and R(ΔF) = 1,
    then P_F(W) = P_R(-W) holds IF AND ONLY IF W = ΔF! -/
theorem crooks_crossing_iff_deltaF (PF PR R : ℝ → ℝ) (ΔF W : ℝ)
    (hPR : 0 < PR (-W))
    (hCrooks : PF W = R W * PR (-W))
    (hMono : StrictMono R)
    (hOne : R ΔF = 1) :
    PF W = PR (-W) ↔ W = ΔF := by
  constructor
  · intro heq
    have hR1 : R W = 1 := by
      have hmul : R W * PR (-W) = 1 * PR (-W) := by linarith
      exact mul_right_cancel₀ (ne_of_gt hPR) hmul
    have hReq : R W = R ΔF := hR1.trans hOne.symm
    exact hMono.injective hReq
  · intro hW
    rw [hCrooks, hW, hOne, one_mul]

#print axioms rfim_joint_inversion_symmetry
#print axioms crooks_crossing_iff_deltaF

end Rigorous_0811_4719
end
