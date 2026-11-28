import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Factorial.Basic

namespace OldSpectra98

def rot (N a : Nat) := (2*a)%N+(2*a)/N
def shift (n s a : Nat) := (List.range s).foldl (fun x _ => rot (2^n) x) a

-- Rotation, exchange of the two periodic columns, and global spin reversal.
def act (n state s : Nat) (swap flip : Bool) : Nat :=
  let N := 2^n
  let a := shift n s (state / N)
  let b := shift n s (state % N)
  let a' := if flip then N-1-a else a
  let b' := if flip then N-1-b else b
  if swap then N*b'+a' else N*a'+b'

def label (n i : Nat) :=
  (List.range n).foldl (fun best s =>
    [false,true].foldl (fun b f => min b (min (act n i s false f)
        (act n i s true f))) best) i

def orbitCount (n : Nat) :=
  ((List.range (2^(2*n))).map (label n)).eraseDups.length

theorem old_block_bounds : [1,2,3,4].map orbitCount=[2,5,8,24] := by native_decide

theorem fresh_primes : 16 > 13 ∧ 13 > 8 ∧ 32 > 31 ∧ 31 > 24 ∧
    Nat.factorial 8 % 13 ≠ 0 ∧ Nat.factorial 24 % 31 ≠ 0 := by native_decide

end OldSpectra98
