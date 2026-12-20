import AbfBulk
import FieldPatch.Torus
import Lower.DSSInfluence

open Cubic Cubic.Lower Cubic.FieldPatch ColumnEnergy Finset
open private spinMean spinMean_site siteSpin edgeSpin spinMean_sum from Switch.Torus
open private spin_sum from FieldPatch.Torus
noncomputable section
namespace ABF
variable {N : ℕ} [NeZero N] {K h : ℝ}

theorem s_eq (b : Bool) : Plus.s b = -sign b := by
  cases b <;> simp [sign]

theorem mass_eq (K h : ℝ) (σ : Config N) :
    DSS.mass (grid K) (fun _ => -h) σ = torusWeight K h σ := by
  rw [grid_mass]
  simp only [Plus.W,Plus.energy,Plus.total,torusWeight,torusSpin,s_eq,
    neg_mul_neg,sum_neg_distrib]

theorem part_eq (N : ℕ) [NeZero N] (K h : ℝ) :
    DSS.part (grid K : Site N → Site N → ℝ) (fun _ => -h) = fieldSpinSum N K h := by
  rw [DSS.part,fieldSpinSum]
  refine spin_sum fun σ => ?_
  exact mass_eq K h σ

theorem mean_eq (K h : ℝ) (v : Site N) :
    DSS.mean (grid K) (fun _ => -h) v = -torusMag N K h := by
  rw [← spinMean_site K h v,spinMean,DSS.mean,DSS.average,part_eq,← neg_div,← sum_neg_distrib]
  refine congrArg (· / fieldSpinSum N K h) (spin_sum fun σ => ?_)
  rw [mass_eq]
  change _ * Plus.s (σ v) = -(_ * sign (σ v))
  rw [s_eq,mul_neg]

theorem corr_eq (K h : ℝ) (v : Site N) (d : Fin 3) :
    DSS.correlation (grid K) (fun _ => -h) v (v + step N d) =
      spinMean K h (edgeSpin (v,d)) := by
  rw [spinMean,DSS.correlation,DSS.average,part_eq]
  refine congrArg (· / fieldSpinSum N K h) (spin_sum fun σ => ?_)
  rw [mass_eq]
  change _ * (Plus.s (σ v) * Plus.s (σ (v + step N d))) =
    _ * (sign (σ v) * sign (σ (v + step N d)))
  rw [s_eq,s_eq,neg_mul_neg]

theorem edge_upper (hK : 0 ≤ K) (h : ℝ) (v : Site N) (d : Fin 3) :
    spinMean K h (edgeSpin (v,d)) - spinMean K 0 (edgeSpin (v,d)) ≤ (torusMag N K h)^2 := by
  have hc := DSS.covariance_le_zero_field (grid K) (grid_nn hK) (fun _ => -h) v (v + step N d)
  rw [corr_eq,mean_eq,mean_eq,neg_mul_neg,show (0 : Site N → ℝ) = (fun _ => -(0:ℝ)) by
    funext; simp,corr_eq] at hc
  linarith only [hc]

theorem dens_sum (N : ℕ) [NeZero N] (K h : ℝ) :
    dens N K h =
    (∑ v : Site N, ∑ d : Fin 3, spinMean K h (edgeSpin (v,d))) / (N:ℝ)^3 := by
  unfold dens area
  rw [spinMean_sum K h (fun v σ => ∑ d : Fin 3, edgeSpin (v,d) σ)]
  simp only [spinMean_sum K h (fun d => edgeSpin (_,d))]

theorem dens_upper (N : ℕ) [NeZero N] (hK : 0 ≤ K) (h : ℝ) :
    dens N K h - dens N K 0 ≤ 3 * (torusMag N K h)^2 := by
  have hn := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N)) : (0:ℝ) < N) 3
  rw [dens_sum,dens_sum,← sub_div,div_le_iff₀ hn,← sum_sub_distrib]
  simp only [← sum_sub_distrib]
  calc
    _ ≤ ∑ _ : Site N, ∑ _ : Fin 3, (torusMag N K h)^2 :=
      sum_le_sum fun v _ => sum_le_sum fun d _ => edge_upper hK h v d
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,card_site,nsmul_eq_mul,
                           Nat.cast_ofNat,Nat.cast_pow]; ring

#print axioms mass_eq
#print axioms edge_upper
#print axioms dens_upper
end ABF