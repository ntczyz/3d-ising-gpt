import EnergyFlip

open Cubic Cubic.Switch Finset
open private graph spinMean spinCov edgeSpin siteSpin ghost_cov gauge_bond
  spinMean_site coupling_response torusMag_range from Switch.Torus
open private torusMag_diff from Switch.StrongBarrier

noncomputable section
namespace ColumnEnergy

theorem cov_nn {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Net V E) (o g x y : V) : 0 ≤ G.cov o g x y := by
  have hu := G.Z_pos univ
  rw [Net.cov, Net.corr, Net.corr, sub_nonneg, div_mul_div_comm,
    div_le_div_iff₀ (mul_pos hu hu) hu, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (G.Z_pair_mul_le univ o g x y) hu.le

variable {N : ℕ} [NeZero N] {K h : ℝ}

theorem endpoint (hK : 0 < K) (hh : 0 < h) (d : Fin 3) :
    (graph N hK hh).cov (some 0) none (some 0) (some (0 + step N d)) =
      torusMag N K h * (1 - spinMean K h (edgeSpin ((0 : Site N),d))) := by
  have hp : (fun σ : Config N => siteSpin 0 σ * edgeSpin (0,d) σ) =
      siteSpin (step N d) := by
    funext σ
    cases hσ : σ 0 <;> simp [siteSpin,edgeSpin,sign,hσ]
  rw [ghost_cov hK hh _ _ _ (gauge_bond ((0 : Site N),d)), spinCov, hp,
    spinMean_site, spinMean_site]
  ring

private theorem field_slice (M : ℝ → ℝ → ℝ)
    (d : Differentiable ℝ (fun x : ℝ × ℝ => M x.1 x.2)) (h : ℝ) :
    Differentiable ℝ (fun K => M K h) := by
  have dp : Differentiable ℝ (fun x : ℝ => (x,h)) := by fun_prop
  exact d.comp dp

theorem mag_diff (N : ℕ) [NeZero N] (h : ℝ) :
    Differentiable ℝ (fun K => torusMag N K h) :=
  field_slice (torusMag N) (torusMag_diff N) h

theorem mag_nn (N : ℕ) [NeZero N] (K : ℝ) (hh : 0 < h) :
    0 ≤ torusMag N K h := (torusMag_range N K hh).1

set_option maxHeartbeats 480000 in
theorem mag_force (hN : 3 ≤ N) (hK : 0 < K) (hh : 0 < h) :
    3 * loss K h * torusMag N K h ≤ deriv (fun J => torusMag N J h) K := by
  rw [coupling_response N hK hh, Fintype.sum_prod_type]
  let a (x : Site N) (d : Fin 3) :=
    (graph N hK hh).cov (some 0) none (some x) (some (x + step N d))
  have ha (x : Site N) (d : Fin 3) : 0 ≤ a x d :=
    cov_nn (graph N hK hh) (some 0) none (some x) (some (x + step N d))
  have keep (d : Fin 3) : loss K h * torusMag N K h ≤
      (graph N hK hh).cov (some 0) none (some 0) (some (0 + step N d)) := by
    rw [endpoint hK hh d, mul_comm]
    exact mul_le_mul_of_nonneg_left (outgoing_loss hN hK.le hh.le d) (mag_nn N K hh)
  have he := sum_le_sum (s := univ) fun d _ => keep d
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc] at he
  have hs : (∑ d, a 0 d) ≤ ∑ x, ∑ d, a x d :=
    single_le_sum (f := fun x => ∑ d, a x d) (fun x _ => sum_nonneg fun d _ => ha x d) (mem_univ 0)
  exact le_trans he hs

#print axioms cov_nn
#print axioms endpoint
#print axioms mag_force

end ColumnEnergy
