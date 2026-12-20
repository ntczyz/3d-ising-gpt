import PrefixRev229Barrier
open Cubic ColumnEnergy ColumnAudit Real Filter Topology Set
noncomputable section
namespace Rev229

def TwoEstimates (K C : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → h ≤ 1 →
    h / rightMag K h ≤ K * energyGain K h + gain K h ∧
      energyGain K h ≤ C * rightMag K h ^ 2

theorem responseCluster {K C a b : ℝ} (kp : 0 < K) (cp : 0 < C) (f : TwoEstimates K C)
    {ι : Type} {l : Filter ι} [l.NeBot] {s : ι → ℝ} (t : Tendsto s l (𝓝[>] 0))
    (m : Tendsto (powerIndex (rightMag K) ∘ s) l (𝓝 a))
    (e : Tendsto (powerIndex (energyGain K) ∘ s) l (𝓝 b)) :
    2*a ≤ b ∧ b ≤ 1-a ∧ a ≤ 1/3 := by
  have p := (Real.tendsto_log_nhdsGT_zero.const_div_atBot (log C)).comp t
  have d := (Real.tendsto_log_nhdsGT_zero.const_div_atBot (log (multiplier K))).comp t
  have u := p.add (m.const_mul 2)
  have v := (d.add e).add m
  rw [zero_add] at u v
  have both := (t.eventually (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num))).mono
    (fun i hi => barrierLogs kp hi.1 hi.2 cp (f (s i) hi.1 hi.2.le).1 (f (s i) hi.1 hi.2.le).2)
  have h : 2*a ≤ b := le_of_tendsto_of_tendsto u e (both.mono (fun _ h => h.1))
  have j : b+a ≤ 1 := le_of_tendsto v (both.mono (fun _ h => h.2))
  exact ⟨h, by linarith only [j], by linarith only [h,j]⟩

theorem fieldPowerBounds {K C a b : ℝ} (kp : 0 < K) (cp : 0 < C)
    (f : TwoEstimates K C) (m : HasPower (rightMag K) a) (e : HasPower (energyGain K) b) :
    2*a ≤ b ∧ b ≤ 1-a ∧ a ≤ 1/3 :=
  responseCluster kp cp f tendsto_id m.2 e.2

theorem sampleBounds {C a b : ℝ} (cp : 0 < C) (f : TwoEstimates onset C)
    (m : agreeAt (deltaSamples onset) a) (e : Tendsto (outer onset) atTop (𝓝 b)) :
    2*a ≤ b ∧ b ≤ 1-a ∧ a ≤ 1/3 ∧ 2*a ≤ (1+a)-b := by
  have w := fieldPowerBounds onset_pos cp f
    ((delta_criterion onset_pos.le).mpr m) ((outer_at_onset b).mpr e)
  exact ⟨w.1,w.2.1,w.2.2,by linarith only [w.2.1]⟩

#print axioms responseCluster
#print axioms fieldPowerBounds
#print axioms sampleBounds

end Rev229
