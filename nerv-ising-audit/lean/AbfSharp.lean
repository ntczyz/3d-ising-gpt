import AbfPoint

open Cubic ColumnAudit ColumnEnergy Filter Topology Set Finset
open Cubic.Locality (flipSite flip_inv)
open private spinMean spinMean_site siteSpin from Switch.Torus
noncomputable section
namespace ABF
variable {K h : ℝ}

theorem finite_gap (N : ℕ) [NeZero N] (hK : 0 ≤ K) (hh : 0 ≤ h) :
    loss K h * (1 + torusMag N K h) ≤ 1 - torusMag N K h := by
  let U (σ : Config N) := torusWeight K h σ * (1 + sign (σ 0))
  let D (σ : Config N) := torusWeight K h σ * (1 - sign (σ 0))
  have one (σ : Config N) : loss K h * U σ ≤ D (flipSite 0 σ) := by
    have pos : 0 ≤ 1 + sign (σ 0) := by cases hx : σ 0 <;> norm_num [sign]
    have e : sign (flipSite 0 σ 0) = -sign (σ 0) := by
      cases hx : σ 0 <;> norm_num [flipSite,sign,hx]
    unfold U D
    rw [e,sub_neg_eq_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (weight_flip hK hh σ) pos
  have tot := sum_le_sum (s := Finset.univ) fun σ _ => one σ
  have eq : (∑ σ : Config N, D (flipSite 0 σ)) = ∑ σ, D σ :=
    Equiv.sum_comp ((flip_inv 0).toPerm _) D
  rw [eq,← mul_sum] at tot
  have iz : (∑ σ : Config N, torusWeight K h σ) = fieldSpinSum N K h := rfl
  simp only [U,D,mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,iz] at tot
  rw [← spinMean_site K h (0 : Site N),spinMean]
  unfold siteSpin
  apply (mul_le_mul_iff_left₀ (fieldSpinSum_pos N K h)).mp
  rw [mul_assoc,add_mul,sub_mul,one_mul,div_mul_cancel₀ _ (fieldSpinSum_pos N K h).ne']
  rw [mul_add]
  exact tot

theorem gap_step {q x y : ℝ} (hq : 0 ≤ q) (hxy : x ≤ y) (hy : q * (1+y) ≤ 1-y) :
    q * (1+x) ≤ 1-x :=
  (mul_le_mul_of_nonneg_left (add_le_add_right hxy 1) hq).trans
    (hy.trans (sub_le_sub_left hxy 1))

theorem sec_gap (hK : 0 ≤ K) (hh : 0 ≤ h) {a : ℝ} (ha : 0 < a) :
    loss K (h+a) * (1 + sec K h a) ≤ 1 - sec K h a := by
  refine le_of_tendsto_of_tendsto
    (((sec_volume hK h a).const_add 1).const_mul (loss K (h+a)))
    ((sec_volume hK h a).const_sub 1) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  let : NeZero N := ⟨by omega⟩
  exact gap_step (loss_pos _ _).le (hiM N K h ha) (finite_gap N hK (add_nonneg hh ha.le))

theorem mag_gap (hK : 0 ≤ K) (hh : 0 ≤ h) :
    loss K h * (1 + rightMag K h) ≤ 1 - rightMag K h := by
  have hl : Tendsto (fun a => loss K (h+a)) (𝓝[>] 0) (𝓝 (loss K h)) := by
    have c : Continuous (fun a => loss K (h+a)) := by unfold loss; fun_prop
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine le_of_tendsto_of_tendsto (hl.mul ((field_sec_right hK h).const_add 1))
    ((field_sec_right hK h).const_sub 1) ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact sec_gap hK hh ha

theorem mag_loss (hK : 0 ≤ K) (hh : 0 < h) :
    loss K h ≤ 1 - rightMag K h :=
  (le_mul_of_one_le_right (loss_pos _ _).le (le_add_of_nonneg_right
    (rightMag_pos hK hh).le)).trans (mag_gap hK hh.le)

theorem mag_square_gap (hK : 0 ≤ K) (hh : 0 < h) :
    4 * loss K h / (1 + loss K h)^2 ≤ 1 - (rightMag K h)^2 := by
  have hp := loss_pos K h
  have hm := rightMag_pos hK hh
  have ht := mag_gap hK hh.le
  have hc : (1 + loss K h) * rightMag K h ≤ 1 - loss K h := by linarith only [ht]
  have hs := pow_le_pow_left₀ (by positivity) hc 2
  rw [div_le_iff₀ (by positivity)]
  linarith only [hs]

theorem energy_sandwich (hK : onset ≤ K) (hh : 0 < h) :
    h * (1 - (rightMag K h)^2) ≤ K * energyGain K h * rightMag K h ∧
    K * energyGain K h * rightMag K h ≤ 3 * K * (rightMag K h)^3 := by
  have hp := onset_pos.trans_le hK
  have hm := rightMag_pos hp.le hh
  have ha := (div_le_iff₀ hm).mp (ordered_bound hK hh)
  have hg := mul_le_mul_of_nonneg_right (gain_mag hp.le hh) hm.le
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (energy_upper hp hh) hp.le) hm.le
  constructor
  · linarith only [ha,hg]
  · linarith only [he]

theorem cubic_bound (hK : onset ≤ K) (hh : 0 < h) :
    h * (4 * loss K h / (1 + loss K h)^2) ≤ 3 * K * (rightMag K h)^3 :=
  (mul_le_mul_of_nonneg_left (mag_square_gap (onset_pos.le.trans hK) hh) hh.le).trans
    ((energy_sandwich hK hh).1.trans (energy_sandwich hK hh).2)

#print axioms finite_gap
#print axioms mag_gap
#print axioms mag_loss
#print axioms mag_square_gap
#print axioms energy_sandwich
#print axioms cubic_bound
end ABF