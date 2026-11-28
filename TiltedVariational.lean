import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace TiltedVariational
open scoped BigOperators
variable {S : Type} [Fintype S]

-- Jensen in a form that keeps all K and h symbolic.
theorem log_average (p z : S → ℝ) (hp : ∀ i, 0 ≤ p i) (hz : ∀ i, 0<z i)
    (hp1 : ∑ i, p i=1) (hmean : ∑ i, p i*z i=1) :
    ∑ i, p i*Real.log (z i) ≤ 0 := by
  calc
    _ ≤ ∑ i, p i*(z i-1) := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hz i)) (hp i))
    _ = 0 := by simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hmean,hp1,sub_self]

theorem stationary_mean (P : S → S → ℝ) (pi f : S → ℝ)
    (stationary : ∀ j, ∑ i, pi i*P i j=pi j) :
    ∑ i, pi i*(∑ j, P i j*f j) = ∑ j, pi j*f j := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← stationary j,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

-- The physical transfer entries are r_i P_ij exp(g_ij), where the trial
-- chain can be at a different temperature. The positive eigenvector at
-- the physical K enters only in the proof.
theorem pressure_lower (P : S → S → ℝ) (pi r v : S → ℝ) (g : S → S → ℝ) (lam : ℝ)
    (pp : ∀ i j, 0≤P i j) (rows : ∀ i, ∑ j, P i j=1)
    (nonneg : ∀ i, 0≤pi i) (total : ∑ i, pi i=1)
    (stationary : ∀ j, ∑ i, pi i*P i j=pi j)
    (rp : ∀ i, 0<r i) (vp : ∀ i, 0<v i) (lp : 0<lam)
    (eigen : ∀ i, ∑ j, r i*P i j*Real.exp (g i j)*v j=lam*v i) :
    ∑ i, pi i*(Real.log (r i) + ∑ j, P i j*g i j) ≤ Real.log lam := by
  let z (i j : S) := r i * Real.exp (g i j)*v j/(lam*v i)
  have mean (i : S) : ∑ j, P i j*z i j=1 := by
    have eq : (∑ j, P i j*z i j) = (∑ j, r i*P i j*Real.exp (g i j)*v j)/(lam*v i) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [z]
      ring
    rw [eq,eigen,div_self (ne_of_gt (mul_pos lp (vp i)))]
  have lz (i j : S) : Real.log (z i j) =
      (Real.log (r i)-Real.log lam-Real.log (v i)) + (g i j+Real.log (v j)) := by
    dsimp [z]
    have rpos := rp i
    have vpos := vp j
    have ipos := vp i
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (vp j).ne',
        Real.log_mul (rp i).ne' (Real.exp_pos _).ne',Real.log_mul lp.ne' (vp i).ne',Real.log_exp]
    ring
  have rowbound (i : S) : Real.log (r i) + (∑ j, P i j*g i j) +
      (∑ j, P i j*Real.log (v j)) ≤ Real.log lam + Real.log (v i) := by
    have h := log_average (P i) (z i) (pp i) (fun j => div_pos (mul_pos (mul_pos (rp i) (Real.exp_pos _)) (vp j)) (mul_pos lp (vp i))) (rows i) (mean i)
    simp only [lz, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, rows, one_mul] at h
    linarith
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (rowbound i) (nonneg i))
  simp only [mul_add, Finset.sum_add_distrib] at h ⊢
  rw [stationary_mean P pi (fun j => Real.log (v j)) stationary, ← Finset.sum_mul, total, one_mul] at h
  linarith

-- Equal incoming and outgoing weights produce an exactly stationary
-- Markov chain, without a detailed-balance assumption.
theorem balanced_stationary (C : S → S → ℝ) (r : S → ℝ) (Z : ℝ)
    (zpos : 0 < Z) (nz : ∀ i, r i ≠ 0) (balance : ∀ j, ∑ i, C i j=r j) (j : S) :
    ∑ i, (r i/Z)*(C i j/r i)=r j/Z := by
  rw [← balance j, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [nz i,zpos.ne']
  ring

#print axioms pressure_lower
#print axioms balanced_stationary
end TiltedVariational


