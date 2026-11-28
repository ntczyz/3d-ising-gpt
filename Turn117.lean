import Mathlib.Data.Rat.Lemmas
namespace Turn117
abbrev P := Array Rat
def one : P := #[1,0,0,0,0,0,0,0]
def edge (v : P) (neg : Bool) : P := (Array.range 8).map fun i =>
  v[i]! + (if i==0 then (0:Rat) else if neg then -v[i-1]! else v[i-1]!)
def pass (old : Array P) := Id.run do
  let mut v := old
  for x in [:64] do
    let mut a := v[x]!
    for k in [:6] do
      if k<3 then a := edge a (x.testBit k != x.testBit (k+3))
      if k%3<2 then a := edge a (x.testBit k != x.testBit (k+1))
    v := v.set! x a
  for k in [:6] do
    let prev := v
    v := (Array.range 64).map fun x =>
      let p := edge prev[x]! false
      let q := edge prev[x ^^^ 2^k]! true
      (Array.range 8).map fun i => (p[i]!+q[i]!)/2
  return v

def pair (v : Array P) : P := Id.run do
  let mut sum := Array.mkArray 8 (0:Rat)
  for x in [:64] do
    let f := v[x]!
    let mut log : P := #[0]
    for j in [:7] do
      let n := j+1
      let mut cross : Rat := 0
      for i in [1:n] do cross := cross+(i:Rat)*log[i]!*f[n-i]!
      log := log.push (f[n]!-cross/(n:Rat))
    let sg : Rat := if x.testBit 0 == x.testBit 5 then 1 else -1
    sum := (Array.range 8).map fun i => sum[i]!+sg*log[i]!
  return sum.map (· /64)

def run := Id.run do
  let mut v := Array.mkArray 64 one
  let mut rows := #[]
  for _ in [:4] do
    v := pass v
    rows := rows.push (pair v)
  return rows
theorem physical_seventh :
    run = #[#[0,0,0,0,0,3,0,-5], #[0,0,0,0,0,3,0,13],
            #[0,0,0,0,0,3,0,13], #[0,0,0,0,0,3,0,13]] := by native_decide
#print axioms physical_seventh
end Turn117

