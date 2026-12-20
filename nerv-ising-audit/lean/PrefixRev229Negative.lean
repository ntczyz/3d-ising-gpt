import PrefixRev229Rates

open Cubic Cubic.Spatial Filter Topology Real ColumnAudit
noncomputable section
namespace Rev229

variable {S : Moments} {m : ℕ → ℝ} {C P : ℝ}

theorem cubeIndex (k : ℕ) : 1 ≤ (2:ℕ)^k := show 0 < (2:ℕ)^k by positivity

theorem fieldsPos (g : FieldGeometry S m C) (k : ℕ) : 0 < fields m k :=
  pivotPos g (cubeIndex k)

theorem scaleDecay (g : FieldGeometry S m C) (k : ℕ) :
    fields m k ≤ span m C / (2:ℝ)^k := by
  have a := spanUnit g (cubeIndex k)
  have b := pivotNorm g (cubeIndex k)
  have v := fieldsPos g k
  have p : 1 ≤ (2:ℝ)^k := by exact_mod_cast cubeIndex k
  change fields m k * _ * _ = 1 at b
  push_cast at a b
  have w := mul_le_mul_of_nonneg_left a (show 0 ≤ fields m k * ((2:ℝ)^k)^2 by positivity)
  rw [le_div_iff₀ (by positivity : 0 < (2:ℝ)^k)]
  have u := le_mul_of_one_le_right (by positivity : 0 ≤ fields m k * 2^k) p
  linarith only [u,w,congrArg (fun x => span m C*x) b]

theorem fieldsLimit (g : FieldGeometry S m C) : Tendsto (fields m) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  exact squeeze_zero (fun n => (fieldsPos g n).le) (scaleDecay g) (h.const_div_atTop _)

theorem strictlyDown (g : FieldGeometry S m C)
    (p : RateAt (fields m) (descent P)) : descent P < 0 := by
  have t := (tendsto_const_div_atTop_nhds_zero_nat (Real.log (span m C))).sub_const (Real.log 2)
  have k : 0 < span m C := zero_lt_one.trans_le (spanSize g)
  refine lt_of_le_of_lt (le_of_tendsto_of_tendsto p t ?_)
    (sub_neg.mpr (log_pos (by norm_num : (1:ℝ)<2)))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h := log_le_log (fieldsPos g n) (scaleDecay g n)
  rw [log_div k.ne' (by positivity),log_pow] at h
  have d := div_le_div_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) n)
  rw [sub_div,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)] at d
  exact d

#print axioms cubeIndex
#print axioms fieldsPos
#print axioms scaleDecay
#print axioms fieldsLimit
#print axioms strictlyDown

end Rev229
