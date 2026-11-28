import Mathlib.Data.Rat.Lemmas
namespace ColumnPhysical117
abbrev Poly := Array Rat
def zeroPoly : Poly := #[0,0,0,0]
def edge (v : Poly) (b : Bool) : Poly :=
  (Array.range 4).map fun i => v[i]! + (if i==0 then (0:Rat) else
    if b then -v[i-1]! else v[i-1]!)

def pass (w : Rat) (old : Array Poly) : Array Poly := Id.run do
  let mut v := old
  for x in [:64] do
    let mut row := v[x]!
    for k in [:6] do
      if k<3 then row := edge row (x.testBit k != x.testBit (k+3))
      if k%3<2 then row := edge row (x.testBit k != x.testBit (k+1))
    v := v.set! x row
  for k in [:6] do
    let prev := v
    for x in [:64] do
      v := v.set! x ((Array.range 4).map fun i =>
        ((1+w)*prev[x]![i]!+(1-w)*prev[x ^^^ 2^k]![i]!)/2)
  return v

def log3 (v : Poly) : Rat := v[3]!-v[1]!*v[2]!+v[1]!^3/3
def pair (v : Array Poly) := ((Array.range 64).map fun x =>
  (if x.testBit 0 == x.testBit 5 then (1:Rat) else -1)*log3 v[x]!).foldl (·+·) 0 / 64

def prediction (w : Rat) (n : Nat) : Rat := Id.run do
  let mut total : Rat := 0
  for i in [1:n+1] do
    for j in [1:n+1] do
      for k in [1:n+1] do
        total := total + w^(i+k) *
          (w^(max i j-min i j)-w^(i+j))*(w^(max j k-min j k)-w^(j+k))
  return 3*total

def check (w : Rat) := Id.run do
  let mut v := Array.mkArray 64 (#[1,0,0,0]:Poly)
  for n in [1:6] do
    v := pass w v
    if pair v != prediction w n then return false
  return true
theorem finite_physics : check (1/2) && check (1/3) = true := by native_decide
#print axioms finite_physics
end ColumnPhysical117
