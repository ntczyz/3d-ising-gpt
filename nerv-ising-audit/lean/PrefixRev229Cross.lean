import PrefixRev229Vanishing

open Cubic ColumnEnergy ColumnAudit Filter Real Topology Set
noncomputable section
namespace Rev229

def hit (t : ℝ) := {h : ℝ | 0 < h ∧ t ≤ gapRatio h}
def balanced (t : ℝ) := sInf (hit t)

theorem ratioPos {x : ℝ} (hx : 0 < x) : 0 < gapRatio x :=
  div_pos (sub_pos.mpr (pressure_gain onset_pos.le hx)) (ColumnEnergy.gain_pos onset_pos hx)

theorem hitBdd (t : ℝ) : BddBelow (hit t) := ⟨0,fun _ h => h.1.le⟩

theorem hitNonempty {t : ℝ} (u : t ≤ gapRatio 1) : (hit t).Nonempty :=
  ⟨1,zero_lt_one,u⟩

theorem balancedPos (r : ResponseLaw) {t : ℝ} (ht : 0 < t) (u : t ≤ gapRatio 1) :
    0 < balanced t := by
  have z : {x : ℝ | gapRatio x < t} ∈ 𝓝[>] (0:ℝ) :=
    (ratioVanishing r).eventually (gt_mem_nhds ht)
  obtain ⟨d,hd,g⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp z
  refine lt_of_lt_of_le (show 0 < d from hd) (le_csInf (hitNonempty u) ?_)
  intro h hmem
  exact le_of_not_gt (fun e => (not_lt_of_ge hmem.2) (g ⟨hmem.1,e⟩))

theorem continuousGain : Continuous (gain onset) := by
  have hf := field_convex onset_pos.le
  suffices Continuous (fieldPressure onset) from this.sub continuous_const
  refine continuous_iff_continuousAt.mpr (fun h => ?_)
  have hi : h ∈ interior (Set.univ : Set ℝ) := by simp
  exact continuousAt_iff_continuous_left'_right'.mpr
    ⟨(hf.hasDerivWithinAt_leftDeriv_of_mem_interior hi).continuousWithinAt,
     (hf.hasDerivWithinAt_rightDeriv_of_mem_interior hi).continuousWithinAt⟩

theorem balanceEq (r : ResponseLaw) {t : ℝ} (ht : 0 < t) (u : t ≤ gapRatio 1) :
    gain onset (balanced t) = t * energyGain onset (balanced t) := by
  let x := balanced t
  have hp : 0 < x := balancedPos r ht u
  apply le_antisymm
  · have lim : Tendsto (gain onset) (𝓝[<] x) (𝓝 (gain onset x)) :=
      continuousGain.continuousAt.continuousWithinAt
    apply le_of_tendsto lim
    filter_upwards [Ioo_mem_nhdsLT hp] with y hy
    have g : gapRatio y < t :=
      lt_of_not_ge (fun b => hy.2.not_ge (csInf_le (hitBdd t) ⟨hy.1,b⟩))
    exact ((div_lt_iff₀ (ColumnEnergy.gain_pos onset_pos hy.1)).mp g).le.trans
      (mul_le_mul_of_nonneg_left (gain_mono_field onset_pos hy.1 hp hy.2.le) ht.le)
  · have ss : hit t ⊆ {y | t * energyGain onset x ≤ gain onset y} := by
      intro y hy
      have hxy : x ≤ y := csInf_le (hitBdd t) hy
      exact (mul_le_mul_of_nonneg_left (gain_mono_field onset_pos hp hy.1 hxy) ht.le).trans
        ((le_div_iff₀ (ColumnEnergy.gain_pos onset_pos hy.1)).mp hy.2)
    exact (closure_minimal ss (isClosed_le continuous_const continuousGain))
      (csInf_mem_closure (hitNonempty u) (hitBdd t))

#print axioms ratioPos
#print axioms hitBdd
#print axioms hitNonempty
#print axioms balancedPos
#print axioms continuousGain
#print axioms balanceEq

end Rev229
