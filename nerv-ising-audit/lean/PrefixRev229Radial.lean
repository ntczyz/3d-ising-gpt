import PrefixRev229Fifth
import PrefixRev229Geometry

open Cubic Cubic.Lower Cubic.FieldPatch ColumnAudit Finset
noncomputable section
namespace Rev229

def CoverAt (U : ℝ) (R : ℕ) : Prop :=
  ∀ r : ℕ, r < R → ((r:ℝ)+1) * Plus.central onset 0 r ≤ U

variable {N n R : ℕ} [NeZero N] {U : ℝ}

theorem radialSumTerm (one : 1 ≤ U) (a : CoverAt U (n+1))
    (hN : 2*(n+1)+1 < N) {o y : Site N} (hy : y ∉ disk o n) :
    DSS.correlation (grid onset) 0 o y * ((n:ℝ)+1)^2 ≤ 9*U^2 := by
  by_cases hn : n = 0
  · subst n
    rw [Nat.cast_zero,zero_add,one_pow,mul_one]
    nlinarith only [one,pair_one (grid onset) o y]
  let r := (n-1)/2
  have l : 2*r+1 ≤ n := by unfold r; omega
  have h : (n:ℝ)+1 ≤ 3*((r:ℝ)+1) := by
    exact_mod_cast (show n+1 ≤ 3*(r+1) by unfold r; omega)
  have b := distant_pair onset_pos.le hy l (by omega)
  have g := (mul_le_mul_of_nonneg_right h (criticalPinNN r)).trans
    (show 3*((r:ℝ)+1)*Plus.central onset 0 r ≤ 3*U by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (a r (by omega)) (by norm_num))
  have w := pow_le_pow_left₀ (mul_nonneg
    (show 0 ≤ (n:ℝ)+1 by positivity) (criticalPinNN r)) g 2
  linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg ((n:ℝ)+1)),w]

theorem shellUniform (one : 1 ≤ U) (a : CoverAt U (n+1))
    (hN : 2*(n+1)+1 < N) (o : Site N) :
    (∑ y ∈ disk o (n+1) \ disk o n, DSS.correlation (grid onset) 0 o y) ≤ 234*U^2 := by
  have v : 1 ≤ ((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le v)
  rw [sum_mul]
  refine (sum_le_sum fun y hy =>
    radialSumTerm one a hN (mem_sdiff.mp hy).2).trans ?_
  rw [sum_const,nsmul_eq_mul,shell_card hN]
  linarith only [mul_le_mul_of_nonneg_right v (sq_nonneg U)]

theorem fullDisc (one : 1 ≤ U) (a : CoverAt U R) (hN : 2*R+1 < N) (o : Site N) :
    (∑ y ∈ disk o R, DSS.correlation (grid onset) 0 o y) ≤ (234*(R:ℝ)+1)*U^2 := by
  induction R with
  | zero =>
    refine (sum_le_sum fun y _ => pair_one (grid onset) o y).trans ?_
    rw [sum_const,nsmul_eq_mul,disk_card hN]
    norm_num
    exact one.trans (le_abs_self U)
  | succ n ih =>
    have b := ih (fun r hr => a r (by omega)) (by omega)
    rw [← sum_sdiff (disk_mono o (Nat.le_succ n))]
    refine (add_le_add (shellUniform one a hN o) b).trans_eq ?_
    rw [Nat.cast_succ]
    ring

#print axioms radialSumTerm
#print axioms shellUniform
#print axioms fullDisc

end Rev229
