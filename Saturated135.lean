import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.GeomSum
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Saturated135
open scoped BigOperators

/-- Partitions of up to six labelled incidences, with cumulants 1, -2 and b.
    At degree six there are 15 pairings and 15 choices of a four-block. -/
def localWeight (b : ℤ) : ℕ → ℤ
  | 0 | 2 => 1
  | 4 => 3 - 2
  | 6 => 15 - 2 * Nat.choose 6 4 + b
  | _ => 0

theorem local_values :
    (List.map (localWeight 0) [0,2,4,6] = [1,1,1,-15]) ∧
    (List.map (localWeight 16) [0,2,4,6] = [1,1,1,1]) := by decide

/-- Quartic moments multiply across sites on each actual even edge support.
    The degree function can come from any finite graph of maximum degree six. -/
theorem quartic_weight {V : Type*} [Fintype V] (d : V → ℕ)
    (admissible : ∀ v, d v = 0 ∨ d v = 2 ∨ d v = 4 ∨ d v = 6) :
    (∏ v, localWeight 0 (d v)) =
      (-15 : ℤ)^(Finset.univ.filter (fun v => d v = 6)).card := by
  classical
  have h (v : V) : localWeight 0 (d v) = (if d v = 6 then (-15:ℤ) else 1) := by
    rcases admissible v with hz|hz|hz|hz <;> rw [hz] <;> decide
  simp_rw [h]
  rw [← Finset.prod_filter]
  simp

theorem first_mark (s : ℕ) :
    ∃ k : ℤ, (-15 : ℤ)^s = 1 - 16*(s:ℤ) + 256*k := by
  induction s with
  | zero => exact ⟨0, by norm_num⟩
  | succ s ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨(s:ℤ) - 15*k, ?_⟩
    rw [pow_succ,h,Nat.cast_succ]
    ring

/-- Along the fixed axis a half-turn pairs the four transverse incidences.
    Evenness at every vertex above the marked bond forces straight continuation. -/
theorem axis_propagation (a : ℕ → ℕ) (bit : ∀ k, a k ≤ 1)
    (y z : ℕ → ℕ)
    (parity : ∀ k, (a k + a (k+1) + 2*y k + 2*z k) % 2 = 0)
    (selected : a 0 = 1) (j : ℕ) : a j = 1 := by
  induction j with
  | zero => exact selected
  | succ k ih =>
    have h := parity k
    have hbit := bit (k+1)
    omega

/-- A single plane reflection gives two independent counts at fixed degrees. -/
theorem reflected_product (p u : ℕ) (hp : 2 ∣ p) (hu : 4 ∣ u) :
    8 ∣ p * u := by
  obtain ⟨i,rfl⟩ := hp
  obtain ⟨j,rfl⟩ := hu
  exact ⟨i*j, by ring⟩

/-- The identity fixed set is the whole marked class. Use mathlib's Burnside theorem. -/
theorem burnside_eight (G X : Type*) [Group G] [MulAction G X]
    [Fintype G] [Fintype X] [∀ g : G, Fintype (MulAction.fixedBy X g)]
    [Fintype (Quotient (MulAction.orbitRel G X))]
    (size : Fintype.card G = 8)
    (fixed : ∀ g : G, g ≠ 1 → 8 ∣ Fintype.card (MulAction.fixedBy X g)) :
    8 ∣ Fintype.card X := by
  classical
  let f := fun g : G => Fintype.card (MulAction.fixedBy X g)
  have total : 8 ∣ ∑ g : G, f g := by
    rw [show (∑ g : G, f g) = _ from MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X, size]
    exact dvd_mul_left _ _
  have rest : 8 ∣ ∑ g ∈ Finset.univ.erase (1:G), f g :=
    Finset.dvd_sum fun g hg => fixed g (Finset.mem_erase.mp hg).1
  have hs := Finset.sum_erase_add Finset.univ f (Finset.mem_univ (1:G))
  have hone : 8 ∣ f 1 := by omega
  let e : MulAction.fixedBy X (1:G) ≃ X :=
    ⟨Subtype.val, fun x => ⟨x, one_smul G x⟩, fun _ => rfl, fun _ => rfl⟩
  exact (Fintype.card_congr e) ▸ hone

def perpendicularPairings : ℕ → List ℕ → ℕ
  | 0, l => if l.isEmpty then 1 else 0
  | _+1, [] => 0
  | n+1, a::l => ((l.filter fun b => a/2 != b/2).map
      (fun b => perpendicularPairings n (l.erase b))).sum

theorem minimal_star : perpendicularPairings 3 [0,1,2,3,4,5] = 8 := by decide

theorem first_discrepancy (m t : ℤ) (hm : 8 ∣ m) :
    128 ∣ 16*m + 256*t := by
  obtain ⟨r,rfl⟩ := hm
  exact ⟨r+2*t, by ring⟩

theorem class_congruence {T : Type*} (s : Finset T) (m : T → ℕ) (w : T → ℤ)
    (marked : 8 ∣ ∑ x ∈ s, w x * (m x : ℤ)) :
    128 ∣ (∑ x ∈ s, w x) - ∑ x ∈ s, w x * (-15 : ℤ)^(m x) := by
  choose k hk using fun x => first_mark (m x)
  obtain ⟨u,hu⟩ := marked
  refine ⟨u - 2 * ∑ x ∈ s, w x * k x,?_⟩
  calc
    _ = ∑ x ∈ s, (16*(w x * (m x : ℤ)) - 256*(w x*k x)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [hk x]
      ring
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu]; ring

/-- Dividing by an odd volume in the thermodynamic normalization preserves
    every known coefficient modulo 128, including at finite truncation. -/
theorem root_at_precision (a b : PowerSeries (ZMod 128)) (v n : ℕ)
    (hv : Nat.Coprime v 128)
    (ha : PowerSeries.constantCoeff _ a = 1) (hb : PowerSeries.constantCoeff _ b = 1)
    (h : PowerSeries.X^(n+1) ∣ a^v - b^v) : PowerSeries.X^(n+1) ∣ a-b := by
  let d := ∑ i ∈ Finset.range v, a^i*b^(v-1-i)
  have hd : (PowerSeries.constantCoeff _ d) = (v : ZMod 128) := by simp [d,ha,hb]
  obtain ⟨unit,hu⟩ := (ZMod.isUnit_iff_coprime v 128).2 hv
  have dinv := PowerSeries.mul_invOfUnit d unit (hd.trans hu.symm)
  obtain ⟨w,hw⟩ := h
  refine ⟨w*PowerSeries.invOfUnit d unit,?_⟩
  calc
    a-b = (a-b)*(d*PowerSeries.invOfUnit d unit) := by rw [dinv,mul_one]
    _ = (d*(a-b))*PowerSeries.invOfUnit d unit := by ring
    _ = _ := by rw [show d*(a-b) = a^v-b^v from geom_sum₂_mul a b v,hw,mul_assoc]

#print axioms local_values
#print axioms quartic_weight
#print axioms axis_propagation
#print axioms first_mark
#print axioms reflected_product
#print axioms burnside_eight
#print axioms minimal_star
#print axioms first_discrepancy
#print axioms class_congruence
#print axioms root_at_precision
end Saturated135
