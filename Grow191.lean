import Stride191
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Ring

/-! All lengths from a five-step suffix. The weights are 1090/5000
and 981/5000, with enough slack to increase both by a factor 1001/1000. -/
namespace Grow191
open Stride191 Finset
open scoped BigOperators
noncomputable section

def value (f : ℕ → ℕ) (i d : ℕ) :=
  if openStep i d then gain d*f (Stride191.next i d) else 0
def step (f : ℕ → ℕ) (i : ℕ) := ∑ d ∈ range 6,value f i d
def words : ℕ → ℕ → ℕ
  | 0,_ => 1
  | k+1,i => step (words k) i

theorem potential (i : ℕ) (u : i<7776) : step pot i ≤ 4990*pot i := by
  have q : step pot i=line i := by
    unfold step
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_succ, sum_range_succ, sum_range_zero,zero_add]
    rfl
  rw [q]
  exact (Stride191.all i u).2.2

theorem weighted (k : ℕ) : ∀ i<7776, 512*words k i ≤ pot i * 4990^k := by
  induction k with
  | zero =>
    intro i u
    simpa only [words,pow_zero,mul_one] using (Stride191.all i u).1
  | succ k ih =>
    intro i u
    apply le_trans (b:=step pot i*4990^k)
    · rw [words,step,step,mul_sum,sum_mul]
      apply sum_le_sum
      intro d _
      rw [value,value]
      split_ifs
      · have h := ih (Stride191.next i d) (Nat.mod_lt _ (by decide))
        linarith only [Nat.mul_le_mul_left (gain d) h]
      · simp
    · have e := Nat.mul_le_mul_right (4990^k) (potential i u)
      rw [pow_succ]
      linarith only [e]

def q : ℝ := 999/1000
def scale : ℝ := 1001/1000/5000

theorem bound (k i : ℕ) (u : i<7776) :
    (words k i:ℝ)*scale^k ≤ 2*q^k := by
  have a := weighted k i u
  have b := (Stride191.all i u).2.1
  have h : words k i ≤ 2*4990^k := by
    have d := Nat.mul_le_mul_right (4990^k) (le_of_lt b)
    omega
  have e : (words k i:ℝ) ≤ 2*(4990:ℝ)^k := by exact_mod_cast h
  apply le_trans (mul_le_mul_of_nonneg_right e (pow_nonneg (by norm_num [scale]) _))
  rw [mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left (by norm_num [scale])
    (by norm_num [scale,q]) k) (by norm_num)

theorem geometric (i : ℕ) (u : i<7776) :
    Summable (fun k : ℕ => (words k i:ℝ)*scale^k) := by
  have h (k : ℕ) : (∑ j ∈ range k, 2*q^j)+2000*q^k=2000 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,pow_succ]
      norm_num [q] at *
      linarith
  have sp : 0≤scale := by norm_num [scale]
  apply summable_of_sum_range_le (c:=2000) (fun k => by positivity)
  intro k
  apply le_trans (sum_le_sum (s:=range k) (fun j _ => bound j i u))
  have p : 0≤q := by norm_num [q]
  linarith only [h k, pow_nonneg p k]

#print axioms potential
#print axioms weighted
#print axioms bound
#print axioms geometric
end
end Grow191
