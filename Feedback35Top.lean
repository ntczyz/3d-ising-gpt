import Feedback35
open scoped BigOperators
namespace Feedback35Top
def fib : Nat → Nat
 | 0 => 0
 | 1 => 1
 | n+2 => fib n+fib (n+1)
theorem fib_add_two (n : Nat) : fib (n+2)=fib n+fib (n+1) := rfl
-- l,r are cuts before and after a column. The same rung b meets both rows.
def odd (l r b : Bool) := xor (xor l r) b
theorem equal_cuts (l top bottom b : Bool)
    (ht : odd l top b=true) (hb : odd l bottom b=true) : top=bottom := by
  revert ht hb; cases l <;> cases top <;> cases bottom <;> cases b <;> decide
def rung (l r : Bool) := !(xor l r)
theorem forced_rung (l r b : Bool) (h : odd l r b=true) : b=rung l r := by
  revert h; cases l <;> cases r <;> cases b <;> decide
def bit (b : Bool) := if b then 1 else 0
theorem column_degree (l r : Bool) : bit l+bit r+bit (rung l r)=1+2*bit (l && r) := by
  cases l <;> cases r <;> decide
-- Count strings with zero or exactly one occurrence of 11, given the previous bit.
def noPair : Nat → Bool → Nat
 | 0,_ => 1
 | n+1,p => noPair n false + (if p then 0 else noPair n true)
def onePair : Nat → Bool → Nat
 | 0,_ => 0
 | n+1,p => onePair n false + (if p then noPair n true else onePair n true)
theorem empty_runs (n : Nat) : noPair n false=fib (n+2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => decide
    | succ n =>
      cases n with
      | zero => decide
      | succ m =>
        have h0:=ih m (by omega)
        have h1:=ih (m+1) (by omega)
        change noPair (m+1) false+(noPair m false+0)=fib (m+2+2)
        rw [add_zero,h0,h1,fib_add_two (m+2),show m+1+2=m+2+1 by omega]
        omega
theorem one_recurrence (n : Nat) :
 onePair (n+3) false=onePair (n+2) false+onePair (n+1) false+noPair n false := by
  simp only [onePair,noPair,Bool.false_eq_true,if_false,if_true,add_zero]
  omega
def convolution (n : Nat) := ∑ i ∈ Finset.range n, fib (i+1)*fib (n-i)
theorem convolution_recurrence (n : Nat) :
 convolution (n+2)=convolution (n+1)+convolution n+fib (n+2) := by
  unfold convolution
  rw [Finset.sum_range_succ, Finset.sum_range_succ (fun i => fib (i+1)*fib (n+2-i)) n]
  rw [Finset.sum_range_succ (fun i => fib (i+1)*fib (n+1-i)) n]
  have split : ∀ i∈Finset.range n, fib (n+2-i)=fib (n+1-i)+fib (n-i) := by
    intro i hi
    have lt:=Finset.mem_range.mp hi
    rw [show n+2-i=(n-i)+2 by omega,fib_add_two,show n+1-i=(n-i)+1 by omega]
    omega
  have sum_split : (∑ i ∈ Finset.range n, fib (i+1)*fib (n+2-i)) =
      (∑ i ∈ Finset.range n, fib (i+1)*fib (n+1-i))+
      (∑ i ∈ Finset.range n, fib (i+1)*fib (n-i)) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [split i hi,Nat.mul_add]
  rw [sum_split]
  simp [show fib 1=1 by decide,show fib 2=1 by decide,show n+2-(n+1)=1 by omega,show n+2-n=2 by omega,show n+1-n=1 by omega]
  omega
theorem marked_pairs (n : Nat) : onePair (n+1) false=convolution n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => decide
    | succ n =>
      cases n with
      | zero => decide
      | succ m =>
        rw [one_recurrence,convolution_recurrence,empty_runs,ih m (by omega),ih (m+1) (by omega)]
end Feedback35Top



