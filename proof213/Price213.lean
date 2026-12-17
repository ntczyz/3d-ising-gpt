import Entropy213
namespace Sparse213
open Finset Real
variable {V : Type} [DecidableEq V]

/-- The side length is w in [s 2^j, 2s 2^j). A = s², s³ ≥ N.
    A central third allows at most 3A/2^j occupied sites on the chosen plane. -/
theorem slotLog (S : Finset V) (k j : ℕ) (A : ℝ)
    (hA : 0 ≤ A) (p : (S.card:ℝ) ≤ 4*A*((2:ℝ)^j)^2)
    (d : (k:ℝ)*2^j ≤ 3*A) :
    log ((S.powerset.filter (fun t => t.card ≤ k)).card : ℝ) ≤
      16*A*(((j:ℝ)+1)/2^j) := by
  have r : 1 ≤ ((2:ℝ)^j)^3 :=
    one_le_pow_of_one_le (one_le_pow_of_one_le (by norm_num) _) _
  refine le_trans (packet_log S k _ r) ?_
  have z : log 2 ≤ 1 := by
    have z' := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have l : log (((2:ℝ)^j)^3) ≤ 3*(j:ℝ) := by
    rw [log_pow, log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α := ℝ) j)]
  have u := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) k)
  have q : (S.card:ℝ)/((2:ℝ)^j)^3 ≤ 4*A/2^j := by
    rw [div_le_div_iff (by positivity) (by positivity)]
    convert mul_le_mul_of_nonneg_right p (by positivity : (0:ℝ)≤2^j) using 1
    ring
  refine le_trans (add_le_add u q) ?_
  rw [← mul_div_assoc, le_div_iff (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right d (Nat.cast_nonneg (α := ℝ) j),
    mul_nonneg hA (Nat.cast_nonneg (α := ℝ) j)]

theorem expense (r : ℕ) (A : ℝ) (f : ℕ → ℝ) (h : ∀ j, f j ≤ 16*A*((j:ℝ)+1)/2^j)
    (hA : 0 ≤ A) : (∑ j ∈ range r, f j) ≤ 64*A := by
  refine le_trans (sum_le_sum (s := range r) (fun j _ => h j)) ?_
  simp_rw [mul_div_assoc, ← mul_sum]
  convert mul_le_mul_of_nonneg_left (boxSum r) (by positivity : (0:ℝ) ≤ 16*A) using 1
  ring

#print axioms slotLog
#print axioms expense
end Sparse213
