import Switch
import Batteries.Tactic.OpenPrivate

open Cubic Cubic.Switch Finset
open private spinMean edgeSpin from Switch.Torus
open Cubic.Locality (flipSite flip_inv)
noncomputable section

namespace ColumnEnergy

variable {N : ℕ} [NeZero N]

def area (σ : Config N) : ℝ :=
  ∑ v, ∑ d : Fin 3, edgeSpin (v,d) σ

def cost (x : Site N) : ℝ := if x = 0 then 2 else 0

omit [NeZero N] in
theorem cost_nn (x : Site N) : 0 ≤ cost x := by
  unfold cost
  split <;> norm_num

theorem cost_sum (N : ℕ) [NeZero N] : (∑ v : Site N, cost v) = 2 := by
  simp [cost]

omit [NeZero N] in
theorem edge_abs (e : Site N × Fin 3) (σ : Config N) :
    edgeSpin e σ = 1 ∨ edgeSpin e σ = -1 := by
  exact (pair_char e.1 (e.1 + step N e.2)).2 σ

omit [NeZero N] in
theorem flip_edge (v : Site N) (d : Fin 3) (σ : Config N) :
    edgeSpin (v,d) σ - (cost v + cost (v + step N d)) ≤
    edgeSpin (v,d) (flipSite 0 σ) := by
  have h₁ : edgeSpin (v,d) σ ≤ 1 := by
    rcases edge_abs (v,d) σ with a | a <;> linarith
  have h₂ : -1 ≤ edgeSpin (v,d) (flipSite 0 σ) := by
    rcases edge_abs (v,d) (flipSite 0 σ) with a | a <;> linarith
  by_cases hv : v = 0
  · have hx : cost v = 2 := if_pos hv
    linarith only [h₁,h₂,hx,cost_nn (v + step N d)]
  by_cases hw : v + step N d = 0
  · have hx : cost (v + step N d) = 2 := if_pos hw
    linarith only [h₁,h₂,hx,cost_nn v]
  simp [edgeSpin, cost, flipSite, hv, hw]

theorem area_flip (σ : Config N) : area σ - 12 ≤ area (flipSite 0 σ) := by
  have cp (d : Fin 3) :
      (∑ v : Site N, (cost v + cost (v + step N d))) = 4 := by
    rw [sum_add_distrib, cost_sum]
    have a : (∑ v : Site N, cost (v + step N d)) = ∑ v : Site N, cost v :=
      Equiv.sum_comp (Equiv.addRight (step N d)) cost
    rw [a, cost_sum]
    norm_num
  have cs : (∑ v : Site N, ∑ d : Fin 3, (cost v + cost (v + step N d))) = 12 := by
    rw [sum_comm]
    simp only [cp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  unfold area
  rw [← cs, ← sum_sub_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [← sum_sub_distrib]
  exact sum_le_sum fun d _ => flip_edge v d σ

theorem field_flip (σ : Config N) :
    torusSpin σ - 2 ≤ torusSpin (flipSite 0 σ) := by
  unfold torusSpin
  rw [← cost_sum N, ← sum_sub_distrib]
  apply sum_le_sum
  intro v _
  by_cases hv : v = 0
  · subst v
    cases hx : σ 0 <;> norm_num [cost,flipSite,sign,hx]
  · simp [cost,flipSite,hv]

def loss (K h : ℝ) : ℝ := Real.exp (-(12*K+2*h))

theorem loss_pos (K h : ℝ) : 0 < loss K h := Real.exp_pos _

theorem weight_flip {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (σ : Config N) :
    loss K h * torusWeight K h σ ≤ torusWeight K h (flipSite 0 σ) := by
  change Real.exp (-(12*K+2*h)) * Real.exp (K * area σ + h * torusSpin σ) ≤
    Real.exp (K * area (flipSite 0 σ) + h * torusSpin (flipSite 0 σ))
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (area_flip σ) hK,
    mul_le_mul_of_nonneg_left (field_flip σ) hh]

omit [NeZero N] in
theorem step_ne (hN : 3 ≤ N) (d : Fin 3) : step N d ≠ 0 := by
  let : Fact (1 < N) := ⟨by omega⟩
  intro e
  have he := congrFun e d
  simp [step] at he

omit [NeZero N] in
theorem outgoing_flip (hN : 3 ≤ N) (d : Fin 3) (σ : Config N) :
    edgeSpin (0,d) (flipSite 0 σ) = -edgeSpin (0,d) σ := by
  have hb (b : Bool) : sign (!b) = -sign b := by cases b <;> norm_num [sign]
  simp [edgeSpin, flipSite, step_ne hN d, hb]

theorem outgoing_loss (hN : 3 ≤ N) {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (d : Fin 3) :
    loss K h ≤ 1 - spinMean K h (edgeSpin ((0 : Site N),d)) := by
  let D (σ : Config N) := torusWeight K h σ * (1 - edgeSpin (0,d) σ)
  have small : loss K h ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have bound (σ : Config N) :
      2 * loss K h * torusWeight K h σ ≤ D σ + D (flipSite 0 σ) := by
    unfold D
    rw [outgoing_flip hN]
    rcases edge_abs (0,d) σ with hc | hc
    · rw [hc]
      linarith only [weight_flip hK hh σ]
    · rw [hc]
      linarith only [mul_le_mul_of_nonneg_right small
        (show 0 ≤ torusWeight K h σ from (Real.exp_pos _).le)]
  have agg := sum_le_sum (s := univ) fun σ _ => bound σ
  have sym : (∑ σ : Config N, D (flipSite 0 σ)) = ∑ σ, D σ :=
    Equiv.sum_comp ((flip_inv 0).toPerm _) D
  have dsum : (∑ σ, D σ) = fieldSpinSum N K h -
      ∑ σ : Config N, torusWeight K h σ * edgeSpin (0,d) σ := by
    simp only [D, mul_sub, mul_one, sum_sub_distrib]
    rfl
  rw [sum_add_distrib, sym, dsum, ← mul_sum] at agg
  have iz : (∑ σ : Config N, torusWeight K h σ) = fieldSpinSum N K h := rfl
  rw [iz] at agg
  rw [spinMean, le_sub_comm, div_le_iff₀ (fieldSpinSum_pos N K h)]
  linarith only [agg]

#print axioms area_flip
#print axioms weight_flip
#print axioms outgoing_loss

end ColumnEnergy
