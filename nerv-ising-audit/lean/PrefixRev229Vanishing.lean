import PrefixRev229Gap
open Cubic ColumnEnergy ColumnAudit Filter Real Topology Set
noncomputable section
namespace Rev229

def gapRatio (h : ℝ) := gain onset h / energyGain onset h

theorem localRatio {C h : ℝ} (c : 0 < C) (p : 0 < h)
    (a : h^6 ≤ C * energyGain onset h ^ 7)
    (w : gain onset h ^ 7 ≤ C*h^8) :
    (gapRatio h)^7 ≤ C^2 * h^2 := by
  rw [gapRatio,div_pow,div_le_iff₀ (pow_pos (ColumnEnergy.gain_pos onset_pos p) 7)]
  refine w.trans ?_
  linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ C*h^2 by positivity)]

theorem ratioVanishing (r : ResponseLaw) :
    Tendsto gapRatio (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,c,b⟩ := r
  have t : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have f := (t.pow 2).const_mul (C^2)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at f
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro u hu
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact hu.trans (div_pos (sub_pos.mpr (pressure_gain onset_pos.le hh))
      (ColumnEnergy.gain_pos onset_pos hh))
  · intro u hu
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),
      f.eventually (gt_mem_nhds (pow_pos hu 7))] with h hh hf
    have q := b h hh.1 hh.2.le
    have x := (localRatio c hh.1 q.2.1 q.2.2).trans_lt hf
    by_contra! hu'
    exact x.not_ge (pow_le_pow_left₀ hu.le hu' 7)

#print axioms localRatio
#print axioms ratioVanishing

end Rev229
