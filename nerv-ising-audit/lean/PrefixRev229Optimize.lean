import PrefixRev229Box
import Columns
open Cubic Cubic.Plus ColumnAudit Real Filter Topology
noncomputable section
namespace Rev229

theorem chooseSide {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    ∃ r : ℕ, 1 ≤ ((r:ℝ)+1)*t^2 ∧ (2*(r:ℝ)+1)*t^2 ≤ 3 := by
  have v := sq_pos_of_pos ht
  let r := ⌊1/t^2⌋₊
  have a : (r:ℝ) ≤ 1/t^2 := Nat.floor_le (by positivity)
  have b : 1/t^2 < (r:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ v] at a
  rw [div_lt_iff₀ v] at b
  exact ⟨r,b.le,by nlinarith only [ht,hu,a]⟩

theorem boxAtStep {D : ℝ} (hd : 0 < D)
    (p : ∀ r : ℕ, ((r:ℝ)+1) * central onset 0 r ^ 2 ≤ D)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    rightMag onset (t^7) ≤ 2*(D+109)*t := by
  obtain ⟨r,v,w⟩ := chooseSide ht hu
  have a : central onset 0 r ^ 2 ≤ D * t^2 := by
    linarith only [mul_le_mul_of_nonneg_right v (sq_nonneg (central onset 0 r)),
      mul_le_mul_of_nonneg_right (p r) (sq_nonneg t)]
  have b : central onset 0 r ≤ (D+1)*t := by
    by_contra! h
    have j := pow_lt_pow_left₀ h (show 0 ≤ (D+1)*t by positivity) (by decide : 2 ≠ 0)
    have k : D ≤ (D+1)^2 := by nlinarith
    linarith only [a,j,mul_le_mul_of_nonneg_right k (sq_nonneg t)]
  have h0 := pow_pos ht 7
  have u := rightDeriv_le_twice_secant (field_convex onset_pos.le)
    h0 (pressure_gain onset_pos.le h0).le
  have q := secant_le_center onset_pos.le (mul_pos (by norm_num : (0:ℝ)<2) h0) r
  change rightMag onset (t^7) ≤ 2*secantP onset (2*t^7) at u
  have j := centralTilt r onset (2*t^7) (by positivity)
  have nw := pow_le_pow_left₀ (show 0 ≤ (2*(r:ℝ)+1)*t^2 by positivity) w 3
  linarith only [u,q,j,b,mul_le_mul_of_nonneg_right nw ht.le]

theorem magnetSeventh {D : ℝ} (hd : 0 < D)
    (p : ∀ r : ℕ, ((r:ℝ)+1) * central onset 0 r ^ 2 ≤ D)
    {h : ℝ} (hh : 0 < h) (hs : h ≤ 1) :
    rightMag onset h ^ 7 ≤ (2*(D+109))^7*h := by
  obtain ⟨t,hv,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    ((continuous_id' (X := ℝ)).pow 7).continuousOn
    (show h ∈ Set.Icc ((0:ℝ)^7) (1^7) from by simpa using And.intro hh.le hs)
  change t^7 = h at he
  have ht : 0 < t := lt_of_le_of_ne hv.1 (by
    intro e
    rw [←e] at he
    norm_num at he
    linarith)
  have x := pow_le_pow_left₀ (rightMag_pos onset_pos.le (pow_pos ht 7)).le
    (boxAtStep hd p ht hv.2) 7
  rw [mul_pow,he] at x
  exact x

#print axioms chooseSide
#print axioms boxAtStep
#print axioms magnetSeventh

end Rev229
