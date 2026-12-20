import PrefixRev229Cross

open Cubic ColumnEnergy ColumnAudit Filter Real Topology Set
noncomputable section
namespace Rev229

theorem minimalField {t y : ℝ} (hy : 0 < y) (e : t * energyGain onset y ≤ gain onset y) :
    balanced t ≤ y :=
  csInf_le (hitBdd t) ⟨hy,(le_div_iff₀ (ColumnEnergy.gain_pos onset_pos hy)).mpr e⟩

theorem balancedStrict (r : ResponseLaw) :
    StrictMonoOn balanced (Ioc 0 (gapRatio 1)) := by
  intro s hs t ht hst
  have hp := balancedPos r ht.1 ht.2
  have ht' := balanceEq r ht.1 ht.2
  have hE := ColumnEnergy.gain_pos onset_pos hp
  have e := (mul_lt_mul_of_pos_right hst hE).trans_eq ht'.symm
  refine (minimalField hp e.le).lt_of_ne ?_
  intro he
  have a := balanceEq r hs.1 hs.2
  rw [he] at a
  exact e.ne a.symm

theorem balancedLimit (r : ResponseLaw) : Tendsto balanced (𝓝[>] 0) (𝓝[>] 0) := by
  have p : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < balanced t := by
    filter_upwards [Ioo_mem_nhdsGT (ratioPos zero_lt_one)] with t ht
    exact balancedPos r ht.1 ht.2.le
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_,?_⟩,p⟩
  · intro a ha
    exact p.mono (fun _ h => ha.trans h)
  · intro b hb
    obtain ⟨x,hx,hxb⟩ := exists_between hb
    filter_upwards [Ioo_mem_nhdsGT (ratioPos hx)] with t ht
    exact lt_of_le_of_lt (csInf_le (hitBdd t) ⟨hx,ht.2.le⟩) hxb

theorem exactThermalMatch (r : ResponseLaw) :
    ThermalMatch (gain onset) (energyGain onset) balanced := by
  refine (tendsto_const_nhds (x := (0:ℝ))).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (ratioPos zero_lt_one)] with t ht
  have h := balancedPos r ht.1 ht.2.le
  have a := ColumnEnergy.gain_pos onset_pos h
  unfold powerIndex
  rw [balanceEq r ht.1 ht.2.le,log_mul ht.1.ne' a.ne',add_div]
  ring

def MatchLaw : Prop :=
  0 < gapRatio 1 ∧
  (∀ t ∈ Ioc 0 (gapRatio 1), 0 < balanced t ∧ balanced t ≤ 1 ∧
    gain onset (balanced t) = t * energyGain onset (balanced t) ∧
    ∀ y : ℝ, 0 < y → t * energyGain onset y ≤ gain onset y → balanced t ≤ y) ∧
  StrictMonoOn balanced (Ioc 0 (gapRatio 1)) ∧
  Tendsto balanced (𝓝[>] 0) (𝓝[>] 0) ∧
  ThermalMatch (gain onset) (energyGain onset) balanced

theorem takeMatch : Supply → MatchLaw := by
  intro s
  have r := takeSeventh s
  refine ⟨ratioPos zero_lt_one,?_,balancedStrict r,balancedLimit r,exactThermalMatch r⟩
  intro t ht
  exact ⟨balancedPos r ht.1 ht.2, csInf_le (hitBdd t) ⟨zero_lt_one,ht.2⟩,
    balanceEq r ht.1 ht.2,fun _ => minimalField⟩

#print axioms minimalField
#print axioms balancedStrict
#print axioms balancedLimit
#print axioms exactThermalMatch
#print axioms takeMatch

end Rev229
