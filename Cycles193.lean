import Mathlib.Data.Nat.Bitwise
/-! A translation and a signed axis permutation fix the initial two steps
of a rooted cubic 8-cycle. The count is for boxes of side >8. -/
namespace Cycles193
set_option maxHeartbeats 14000000
set_option maxRecDepth 12000

def O : Nat := 8+16*8+256*8
def near (u : Nat) : List Nat :=
  [u+1,u-1,u+16,u-16,u+256,u-256]
def step (u v : Nat) := max u v-min u v
def kind (n : Nat) : Nat :=
  if n%16==6 || (n/16)%16==6 || n/256==6 then 620 else
  if n%16==0 || (n/16)%16==0 || n/256==0 then 440 else 422

def go : Nat → Nat → List Nat → Nat → List Nat
  | 0,u,_,n => if (near u).contains O then [kind (n+step u O)] else []
  | k+1,u,s,n => (near u).bind fun v =>
     if s.contains v then [] else go k v (v::s) (n+step u v)
def straight := go 5 (O+2) [O,O+1,O+2] 2
def turn := go 5 (O+17) [O,O+1,O+17] 17
def total (j : Nat) := 6*(straight.count j+4*turn.count j)

theorem census : [620,440,422].map total = [96,240,2976] := by decide
#print axioms census
end Cycles193
