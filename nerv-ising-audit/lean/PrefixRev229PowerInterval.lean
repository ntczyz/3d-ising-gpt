import PrefixRev229Isotherm

open Cubic ColumnAudit Filter Real Topology
noncomputable section
namespace Rev229

theorem slopeCap {q : ℝ} (m : HasPower (rightMag onset) q) : q ≤ 1/3 := by
  let D := multiplier onset * 3
  have v := multiplierPos onset_pos
  have d : 0 < D := by unfold D; positivity
  have a := (Real.tendsto_log_nhdsGT_zero.const_div_atBot (log D)).add (m.2.const_mul 3)
  rw [zero_add] at a
  suffices 3*q ≤ 1 by linarith only [this]
  apply le_of_tendsto a
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with h p
  obtain ⟨b,c⟩ := actualEstimates le_rfl h p.1 p.2.le
  have l : h ≤ D * rightMag onset h ^ 3 := barrierPair onset_pos p.1 p.2.le b c
  have s := log_le_log p.1 l
  have r := log_neg p.1 p.2
  rw [log_mul d.ne' (pow_ne_zero _ (rightMag_pos onset_pos.le p.1).ne'),log_pow] at s
  push_cast at s
  have t := div_le_div_of_nonpos_of_le r.le s
  rw [div_self r.ne,add_div,mul_div_assoc] at t
  exact t

theorem indexFloor {P : ℝ} (v : log P < -log 2) (d : 0 < 2*log 8 + log P) :
    1/5 < axisIndex P := by
  have l : log 8 = 3*log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num,log_pow]
    norm_num
  rw [axisIndex,lt_div_iff₀ d]
  linarith only [l,v]

theorem invertInterval {q : ℝ} (h : 1/5 < q) (k : q ≤ 1/3) :
    3 ≤ 1/q ∧ 1/q < 5 ∧ (1/q)⁻¹ = q := by
  have p : 0 < q := by linarith only [h]
  rw [le_div_iff₀ p,div_lt_iff₀ p,one_div,inv_inv]
  exact ⟨by linarith only [k],by linarith only [h],rfl⟩

#print axioms slopeCap
#print axioms indexFloor
#print axioms invertInterval

end Rev229
