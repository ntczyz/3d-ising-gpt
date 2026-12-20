import PrefixRev229Thermal
import FieldPatch.Result

open Cubic Cubic.Plus ColumnAudit Filter Real Topology
noncomputable section
namespace Rev229

theorem fromFieldRows {H t : ℝ} (hd : 1 ≤ H)
    (p : ∀ r : ℕ, ((r:ℝ)+1) * central onset 0 r ^ 2 ≤ H)
    (ht : 0 < t) (hu : t ≤ 1) :
    rightMag onset (t^5) ≤ 2812*H*t := by
  obtain ⟨r,v,w⟩ := chooseSide ht hu
  have H0 : 0 < H := zero_lt_one.trans_le hd
  have a : central onset 0 r ^ 2 ≤ H * t^2 := by
    linarith only [mul_le_mul_of_nonneg_right v (sq_nonneg (central onset 0 r)),
      mul_le_mul_of_nonneg_right (p r) (sq_nonneg t)]
  have b : central onset 0 r ≤ 2*H*t := by
    by_contra! h
    have j := pow_lt_pow_left₀ h (show 0 ≤ 2*H*t by positivity) (by decide : 2 ≠ 0)
    have k : H ≤ (2*H)^2 := by nlinarith only [hd]
    linarith only [a,j,mul_le_mul_of_nonneg_right k (sq_nonneg t)]
  have h0 := pow_pos ht 5
  have u := rightDeriv_le_twice_secant (field_convex onset_pos.le)
    h0 (pressure_gain onset_pos.le h0).le
  have h2 : 0 < 2*t^5 := by positivity
  have g := FieldPatch.pressure (R := r) hd onset_pos.le h2 (fun i _ => p i)
  have v2 := (div_le_iff₀ h2).mpr (g.trans_eq (mul_comm _ _))
  have c : ((r:ℝ)+1)*t^2 ≤ 3 := by
    nlinarith only [w,mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (sq_nonneg t)]
  have d := pow_le_pow_left₀ (show 0 ≤ ((r:ℝ)+1)*t^2 by positivity) c 2
  change rightMag onset (t^5) ≤ 2 * ((fieldPressure onset (2*t^5) -
    fieldPressure onset 0) / (2*t^5)) at u
  linarith only [u,v2,b,mul_le_mul_of_nonneg_right d (mul_pos H0 ht).le]

theorem fifthMag {H : ℝ} (hd : 1 ≤ H)
    (p : ∀ r : ℕ, ((r:ℝ)+1) * central onset 0 r ^ 2 ≤ H)
    {h : ℝ} (hh : 0 < h) (hs : h ≤ 1) :
    rightMag onset h ^ 5 ≤ (2812*H)^5*h := by
  obtain ⟨t,hv,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    ((continuous_id' (X := ℝ)).pow 5).continuousOn
    (show h ∈ Set.Icc ((0:ℝ)^5) (1^5) from by simpa using And.intro hh.le hs)
  change t^5 = h at he
  have ht : 0 < t := lt_of_le_of_ne hv.1 (by
    intro e
    rw [←e] at he
    norm_num at he
    linarith)
  have x := pow_le_pow_left₀ (rightMag_pos onset_pos.le (pow_pos ht 5)).le
    (fromFieldRows hd p ht hv.2) 5
  rw [mul_pow,he] at x
  exact x

#print axioms fromFieldRows
#print axioms fifthMag

end Rev229
