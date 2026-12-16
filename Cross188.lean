import Shell188
import Mathlib.Tactic.NormNum

/-! For k=r+1, the fourth-band correction changes upon adding the
shell of radius k+1. This file proves the distance identities from the
two last-meeting counts in Cross188.md. -/
namespace Cross188
open Shell188 Finset
open scoped BigOperators

theorem lower (n j : ℕ) :
    heights (n+1) (j+1) - heights n (j+1) = heights (n+1) j := by
  unfold heights
  rw [show j+1+(n+1)=j+1+n+1 by omega,Nat.choose_succ_succ',
        show j+(n+1)=j+1+n by omega,Nat.cast_add,add_sub_cancel_right]

theorem lower2 (n j : ℕ) :
    heights (n+2) (j+2) - 2*heights (n+1) (j+2) + heights n (j+2) =
      heights (n+2) j := by
  linarith only [lower n (j+1),lower (n+1) (j+1),lower (n+1) j]

theorem linear (n : ℕ) :
    heights (n+2) 1 - 2*heights (n+1) 1 + heights n 1 = 0 := by
  have a := lower (n+1) 0
  have b := lower n 0
  have h (j : ℕ) : heights j 0 = 1 := by simp [heights]
  rw [h] at a b
  linarith only [a,b]

def walk (k i n : ℕ) := heights n (2*(k+1))-heights n (2*i+1)
def trim (k i n : ℕ) :=
  heights (n+2) (2*k) - if i=0 then 0 else heights (n+2) (2*i-1)

theorem trim_step (k i n : ℕ) :
    trim k i n = walk k i (n+2)-2*walk k i (n+1)+walk k i n := by
  have h := lower2 n (2*k)
  rw [show 2*k+2=2*(k+1) by omega] at h
  unfold trim walk
  cases i with
  | zero =>
    rw [if_pos rfl]
    linarith only [h,linear n]
  | succ j =>
    rw [if_neg (Nat.succ_ne_zero j)]
    have u := lower2 n (2*(j+1)-1)
    rw [show 2*(j+1)-1+2=2*(j+1)+1 by omega] at u
    linarith only [h,u]

def allPairs (k n : ℕ) : ℚ :=
  4*(∑ i ∈ range (k+1), B i*F (k-i)*trim k i n) - 2*trim k k n

def sameFirst (r n : ℕ) : ℚ :=
  8*(∑ i ∈ range (r+1), B i*F (r-i)*trim (r+1) (i+1) n)
     - 2*trim (r+1) (r+1) n

def J (r n : ℕ) := 4*(allPairs (r+1) n + sameFirst r n)

theorem all_diff (k n : ℕ) :
    allPairs k n = shell k (n+2)-2*shell k (n+1)+shell k n := by
  have p : (∑ i ∈ range (k+1), B i*F (k-i)*trim k i n) =
      (∑ i ∈ range (k+1), B i*F (k-i)*walk k i (n+2)) -
      2*(∑ i ∈ range (k+1), B i*F (k-i)*walk k i (n+1)) +
      (∑ i ∈ range (k+1), B i*F (k-i)*walk k i n) := by
    rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl ?_
    intros
    rw [trim_step]
    ring
  rw [allPairs,p,trim_step]
  unfold shell walk
  ring

theorem spec (r i n : ℕ) : trim (r+1) (i+1) n = walk r i (n+2) := by
  rw [trim,walk,if_neg (Nat.succ_ne_zero _),show 2*(i+1)-1=2*i+1 by omega]

theorem axis (r n : ℕ) : walk r r (n+2) = heights (n+1) (2*(r+1)) := by
  have h := lower (n+1) (2*r+1)
  rw [show 2*r+1+1=2*(r+1) by omega] at h
  unfold walk
  linarith only [h]

theorem same_diff (r n : ℕ) :
    sameFirst r n = 2*shell r (n+2)+2*heights (n+1) (2*(r+1)) := by
  unfold sameFirst
  simp_rw [spec]
  rw [← axis]
  unfold shell walk
  ring

/-- All orders k=r+1≥1 and every separation n≥0. -/
theorem recurrence (r n : ℕ) :
    J r n =
    4*(shell (r+1) (n+2) - 2*shell (r+1) (n+1) + shell (r+1) n)
    +8*shell r (n+2)+8*heights (n+1) (2*(r+1)) := by
  rw [J,all_diff,same_diff]
  ring

theorem first_checks : J 0 0 = 528 ∧ J 0 1 = 992 ∧ J 1 0=4016 ∧ J 1 1=10768 := by
  norm_num [J,allPairs,sameFirst,trim,heights,B,F,Finset.sum_range_succ,Nat.choose]

#print axioms trim_step
#print axioms all_diff
#print axioms same_diff
#print axioms recurrence
#print axioms first_checks
end Cross188
