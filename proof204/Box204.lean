import LogBox204

namespace Rim204
open Finset PowerSeries
open scoped BigOperators Classical
noncomputable section
variable {L b c : ℕ}

lemma plane_low (T : Plane b c) : boundary T ≠ 1 := by
  by_cases h : T.Nonempty
  · have := at_least_two h
    omega
  · simp [not_nonempty_iff_eq_empty.mp h]

lemma box_low (S : Box L b c) : transverse S ≠ 1 := by
  intro eq
  have each (i) : boundary (S i) = 0 := by
    have hi : boundary (S i) ≤ transverse S :=
      single_le_sum (f := fun j => boundary (S j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have := plane_low (S i)
    omega
  simp [transverse,each] at eq

variable (F : Type*) [Field F]

def two (b c : ℕ) : Rows F :=
  excitation F (fun T : Plane b c => T.card) boundary

def three (L b c : ℕ) : Rows F :=
  excitation F (fun S : Box L b c => longitudinal S) transverse

theorem two_good (b c : ℕ) : Good (two F b c) :=
  good_excitation F _ _ slice_upper plane_low

theorem three_good (L b c : ℕ) : Good (three F L b c) :=
  good_excitation F _ _ run_upper box_low

theorem exact_slice (L b c r k : ℕ) (hk : k < r) :
    (coeff _ (2*r) (three F L b c)).coeff (r^2-k) =
      (L:F) * (coeff _ (2*r) (two F b c)).coeff (r^2-k) := by
  rw [three,two,count_at,count_at]
  let g := fun S : Box L b c => pick F (longitudinal S) (transverse S) (r^2-k) (2*r)
  have sup (S) (h : g S ≠ 0) : ∃ i T, T.Nonempty ∧ S = spike i T := by
    dsimp only [g,pick] at h
    by_cases hb : transverse S = 2*r ∧ 0 < 2*r
    · rw [if_pos hb] at h
      by_cases ha : longitudinal S = r^2-k
      · exact unique_slice hk ha hb.1
      · exact False.elim (h (if_neg ha))
    · exact False.elim (h (if_neg hb))
  change ∑ S, g S = _
  rw [sum_slice g sup]
  dsimp only [g]
  simp_rw [(spike_weight _ _).1,(spike_weight _ _).2]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- Exact finite-volume identity. The planar series on the right uses
    Q as a minus-spin activity, not a longitudinal coupling. -/
theorem box_band (L b c r k : ℕ) (hk : k < r) :
    (coeff _ (2*r) (logSeries (three F L b c))).coeff (r^2-k) =
      (L:F) * (coeff _ (2*r) (logSeries (two F b c))).coeff (r^2-k) := by
  rw [log_rim (three_good F L b c) r k hk, log_rim (two_good F b c) r k hk]
  exact exact_slice F L b c r k hk

/-- Per-site normalization on both sides. -/
theorem normalized_band [CharZero F] (L b c r k : ℕ) (hL : 0 < L) (hk : k < r) :
    (coeff _ (2*r) (logSeries (three F L b c))).coeff (r^2-k) /
      ((L:F)*((b:F)*c)) =
    (coeff _ (2*r) (logSeries (two F b c))).coeff (r^2-k) / ((b:F)*c) := by
  rw [box_band F L b c r k hk]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hL.ne')

#print axioms two_good
#print axioms three_good
#print axioms exact_slice
#print axioms box_band
#print axioms normalized_band
end
end Rim204
