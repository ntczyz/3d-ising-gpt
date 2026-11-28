import Lean
namespace Bulk4

-- Dimensionless integer transfer weights at exp(2K)=2. A bit of 1
-- denotes a positive spin. The fixed-fixed bonds are factored out.
inductive Boundary | pinned | periodic

def bit (s i : Nat) := (s >>> i) % 2
def eqBond (s i j : Nat) : Nat := if bit s i == bit s j then 1 else 0

def weight (b : Boundary) (s : Nat) : Nat := Id.run do
  let mut n := 0
  for i in [0:16] do
    if i%4 < 3 then n := n + eqBond s i (i+1)
    if i/4 < 3 then n := n + eqBond s i (i+4)
  for j in [0:4] do
    match b with
    | .pinned =>
      n := n + bit s (4*j) + bit s (4*j+3) + bit s j + bit s (12+j)
    | .periodic =>
      n := n + eqBond s (4*j) (4*j+3) + eqBond s j (12+j)
  return 2^n

def applyA (weights v : Array Nat) : Array Nat := Id.run do
  let mut w := v
  for j in [0:16] do
    let half := 2^j
    for group in [0:2^(15-j)] do
      for off in [0:half] do
        let i := 2*half*group+off
        let a := w[i]!
        let b := w[i+half]!
        w := w.set! i (2*a+b)
        w := w.set! (i+half) (a+2*b)
  for i in [0:65536] do
    w := w.set! i (weights[i]! * w[i]!)
  return w

def eighthPower (weights : Array Nat) : Array Nat := Id.run do
  let mut v := Array.mkArray 65536 1
  for _ in [0:8] do
    v := applyA weights v
  return v

-- Componentwise Collatz bounds using the positive vector A^8 1.
def certificate (b : Boundary) : Bool := Id.run do
  let ws := ((List.range 65536).map (weight b)).toArray
  let v := eighthPower ws
  let w := applyA ws v
  for i in [0:65536] do
    if v[i]! == 0 then return false
    match b with
    | .pinned => if w[i]! < 95704310000000000*v[i]! then return false
    | .periodic => if 377746940000000*v[i]! < w[i]! then return false
  return true

theorem pinned_lower : certificate .pinned = true := by native_decide
theorem periodic_upper : certificate .periodic = true := by native_decide
#print axioms pinned_lower
#print axioms periodic_upper
end Bulk4
