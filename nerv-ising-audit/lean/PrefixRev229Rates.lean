import PrefixRev229Sandwich

open Cubic Cubic.Spatial Filter Topology Real ColumnAudit
noncomputable section
namespace Rev229

def RateAt (v : ℕ → ℝ) (a : ℝ) := Tendsto (fun k => Real.log (v k) / k) atTop (𝓝 a)
def fields (m : ℕ → ℝ) (k : ℕ) := pivot m (2^k)
def rise (P : ℝ) := Real.log P / 2
def descent (P : ℝ) := -(3*Real.log 2 + rise P)

variable {S : Moments} {m : ℕ → ℝ} {C P : ℝ}

theorem sampleRise (g : FieldGeometry S m C) (pos : 0 < P)
    (p : Tendsto (fun r => axial S (2*r) / axial S r) atTop (𝓝 P)) :
    RateAt (fun k => m (2^k)) (rise P) := by
  have h := mean_log_of_ratio (fun k => show 0 < Cubic.Spatial.g S k by
      rw [Cubic.Spatial.g,←g.m_square]; exact sq_pos_of_pos (g.m_pos _))
    pos (dyadic_axial p)
  refine (h.div_const 2).congr' (Eventually.of_forall (fun k => ?_))
  rw [Cubic.Spatial.g,←g.m_square,log_pow]
  push_cast
  ring

theorem sampleDescent (g : FieldGeometry S m C)
    (p : RateAt (fun k => m (2^k)) (rise P)) : RateAt (fields m) (descent P) := by
  unfold RateAt at p
  refine ((p.const_add (3*Real.log 2)).neg).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have ne : (k:ℝ) ≠ 0 := by positivity
  rw [fields,pivot,log_div one_ne_zero (mul_pos (by positivity) (g.m_pos _)).ne',
    log_one,log_mul (by positivity) (g.m_pos _).ne',log_pow,Nat.cast_pow,log_pow]
  push_cast
  field_simp
  ring

theorem sampleMoment (g : FieldGeometry S m C)
    (p : RateAt (fun k => m (2^k)) (rise P)) :
    RateAt (fun k => rightMag onset (fields m k)) (rise P) := by
  obtain ⟨D,E,hD,hE,c⟩ := sampleScale g
  unfold RateAt at p
  have a := p.sub (tendsto_const_div_atTop_nhds_zero_nat (Real.log D))
  have b := (tendsto_const_div_atTop_nhds_zero_nat (Real.log E)).add p
  rw [sub_zero] at a
  rw [zero_add] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a b ?_ ?_
  · refine Eventually.of_forall fun k => ?_
    have r : 1 ≤ (2:ℕ)^k := show 0 < (2:ℕ)^k by positivity
    have l := log_le_log (g.m_pos _) (c (2^k) r).1
    rw [log_mul hD.ne' (rightMag_pos onset_pos.le (pivotPos g r)).ne'] at l
    rw [←sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr l) (Nat.cast_nonneg _)
  · refine Eventually.of_forall fun k => ?_
    have r : 1 ≤ (2:ℕ)^k := show 0 < (2:ℕ)^k by positivity
    have l := log_le_log (rightMag_pos onset_pos.le (pivotPos g r)) (c (2^k) r).2
    rw [log_mul hE.ne' (g.m_pos _).ne'] at l
    rw [←add_div]
    exact div_le_div_of_nonneg_right l (Nat.cast_nonneg _)

#print axioms sampleRise
#print axioms sampleDescent
#print axioms sampleMoment

end Rev229
