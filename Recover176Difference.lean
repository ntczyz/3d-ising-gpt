import Recover176Interval
import InverseLimit148
namespace Recover176
open InverseLimit148 Finset Filter
open scoped BigOperators Topology
noncomputable section

def stride (d : ℕ) (c : ℕ → ℝ) (r : ℕ) := c (d*r)

/-- Forward differences with sign chosen to keep the spectrum nonnegative. -/
def dif (C : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => C
  | j+1 => fun r => dif C j r - dif C j (r+1)

def partialSum (d s : ℕ) (C : ℕ → ℝ) (r : ℕ) : ℕ → ℝ
  | 0 => 0
  | j+1 => partialSum d s C r j + wt d s j * dif C j (r+1)

theorem dif_eq (μ : Spectrum) (d j r : ℕ) :
    dif (stride d (moment μ)) j r = avg μ (fun x => x^(d*r)*(1-x^d)^j) := by
  induction j generalizing r with
  | zero => simp [dif,stride,moment,avg]
  | succ j ih =>
    simp only [dif,ih,avg,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [Nat.mul_succ,pow_add,pow_succ]
    ring

theorem sum_eq (μ : Spectrum) (d s r j : ℕ) :
    partialSum d s (stride d (moment μ)) r j = avg μ (fun x => x^(d*r)*lo d s j x) := by
  induction j with
  | zero => simp [partialSum,lo,avg]
  | succ j ih =>
    rw [partialSum,ih,dif_eq,avg,avg,avg,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [lo,gap,Nat.mul_succ,pow_add]
    ring

theorem finite_sandwich (μ : Spectrum) {d s : ℕ} (hd : 0 < d) (hs : s ≤ d) (r j : ℕ) :
    let C := stride d (moment μ)
    partialSum d s C r j ≤ moment μ (d*r+s) ∧
      moment μ (d*r+s) ≤ partialSum d s C r j + wt d s j * dif C j r := by
  dsimp only
  rw [sum_eq,dif_eq,moment,avg,avg,avg,mul_sum,←sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro i hi
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pointwise hd hs j (μ.pos i hi) (μ.unit i hi)).1 (pow_pos (μ.pos i hi) _).le)
      (μ.nonneg i hi)
  · apply sum_le_sum
    intro i hi
    rw [pow_add]
    have t := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pointwise hd hs j (μ.pos i hi) (μ.unit i hi)).2
      (pow_pos (μ.pos i hi) (d*r)).le) (μ.nonneg i hi)
    exact t.trans_eq (by unfold Recover176.hi gap;ring)

theorem dif_nonneg (μ : Spectrum) (d j r : ℕ) : 0 ≤ dif (stride d (moment μ)) j r := by
  rw [dif_eq]
  apply sum_nonneg
  intro i h
  exact mul_nonneg (μ.nonneg i h) (mul_nonneg (pow_pos (μ.pos _ h) _).le
    (pow_nonneg (sub_nonneg.mpr (pow_le_one d (μ.pos _ h).le (μ.unit _ h))) _))

#print axioms dif_eq
#print axioms sum_eq
#print axioms finite_sandwich
end
end Recover176
