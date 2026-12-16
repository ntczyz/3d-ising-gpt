import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Arbitrary-node divided differences. Each row of the nearest-neighbour
series is a linear combination of falling factorials in the number of
transverse directions. The ordinary leading coefficient is recovered
on ANY increasing set of k+1 nodes. -/
namespace Nodes190
open Finset
open scoped BigOperators
noncomputable section

def dd (x : ℕ → ℝ) (f : ℝ → ℝ) : ℕ → ℕ → ℝ
  | 0,i => f (x i)
  | n+1,i => (dd x f n (i+1) - dd x f n i)/(x (i+(n+1))-x i)

def fall : ℕ → ℝ → ℝ
  | 0,_ => 1
  | k+1,z => (z-k)*fall k z

def row (c : ℕ → ℝ) (n : ℕ) (z : ℝ) :=
  ∑ k ∈ range (n+1), c k * fall k z

variable {x : ℕ → ℝ}
theorem scale (x : ℕ → ℝ) (a : ℝ) (f : ℝ → ℝ) (n i : ℕ) :
    dd x (fun z => a*f z) n i=a*dd x f n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [dd,dd,ih,ih]
    ring

theorem split (x : ℕ → ℝ) (f g : ℝ → ℝ) (n i : ℕ) :
    dd x (fun z => f z+g z) n i=dd x f n i+dd x g n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [dd,dd,dd,ih,ih]
    ring

theorem gap (h : StrictMono x) (n i : ℕ) : 0<x (i+(n+1))-x i :=
  sub_pos.mpr (h (by omega))

theorem step (h : StrictMono x) (f : ℝ → ℝ) (n i : ℕ) :
    dd x f (n+1) i*(x (i+(n+1))-x i) = dd x f n (i+1)-dd x f n i := by
  rw [dd,div_mul_cancel₀ _ (gap h n i).ne']

theorem times (h : StrictMono x) (f : ℝ → ℝ) (a : ℝ) (n i : ℕ) :
    dd x (fun z => (z-a)*f z) (n+1) i =
       (x i-a)*dd x f (n+1) i + dd x f n (i+1) := by
  induction n generalizing i with
  | zero =>
    apply mul_right_cancel₀ (gap h 0 i).ne'
    rw [step h,add_mul,mul_assoc,step h]
    simp only [dd]
    ring
  | succ n ih =>
    apply mul_right_cancel₀ (gap h (n+1) i).ne'
    rw [step h,add_mul,mul_assoc,step h,ih,ih]
    have e := step h f n (i+1)
    rw [show i+1+(n+1)=i+(n+1+1) by omega] at e
    linear_combination -e

theorem upper (h : StrictMono x) (r n i : ℕ) (hn : r<n) :
    dd x (fall r) n i=0 := by
  induction r generalizing n i with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      induction n generalizing i with
      | zero => simp [dd,fall]
      | succ n ih =>
        rw [dd,ih _ (by omega),ih _ (by omega),sub_self,zero_div]
  | succ r ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [show fall (r+1)=fun z => (z-r)*fall r z by rfl,
          times h,ih _ _ (by omega),ih _ _ (by omega),mul_zero,add_zero]

theorem main (h : StrictMono x) (n i : ℕ) : dd x (fall n) n i=1 := by
  induction n generalizing i with
  | zero => simp [dd,fall]
  | succ n ih =>
    rw [show fall (n+1)=fun z => (z-n)*fall n z by rfl,times h,upper h _ _ _ (by omega),
        ih,mul_zero,zero_add]

theorem sum_dd (x : ℕ → ℝ) (c : ℕ → ℝ) (k n i : ℕ) :
    dd x (row c k) n i = ∑ j ∈ range (k+1), c j*dd x (fall j) n i := by
  induction k with
  | zero =>
    have e : row c 0 = fun z => c 0*fall 0 z := by funext z; simp [row]
    rw [e,scale]
    simp
  | succ k ih =>
    have e : row c (k+1) = fun z => row c k z+c (k+1)*fall (k+1) z := by
      funext z
      unfold row
      rw [sum_range_succ _ (k+1)]
    rw [e,split,ih,scale,sum_range_succ _ (k+1)]

theorem coefficient (h : StrictMono x) (c : ℕ → ℝ) (n i : ℕ) :
    dd x (row c n) n i = c n := by
  rw [sum_dd,sum_range_succ,main h,mul_one]
  have z : (∑ j ∈ range n, c j*dd x (fall j) n i)=0 := by
    refine sum_eq_zero (fun j hj => ?_)
    rw [upper h j n i (mem_range.mp hj),mul_zero]
  rw [z,zero_add]

#print axioms scale
#print axioms split
#print axioms times
#print axioms upper
#print axioms main
#print axioms sum_dd
#print axioms coefficient
end
end Nodes190
