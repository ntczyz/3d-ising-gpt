import Mathlib.Data.Rat.Lemmas
namespace PairSeries116
abbrev Poly := Array Rat

def mulEdge (v : Poly) (s : Rat) : Poly :=
  (Array.range 6).map fun i => v[i]! + (if i==0 then (0:Rat) else s*v[i-1]!)

def signEdge (b : Bool) (c : Bool) : Rat := if b == c then 1 else -1

-- Terminal horizontal edges are stripped; their logarithms have no
-- diagonal corner-pair Fourier coefficient.
def twoLayers (x : Nat) : Poly := Id.run do
  let mut sum := Array.mkArray 6 (0:Rat)
  for y in [:64] do
    let mut a : Poly := #[1,0,0,0,0,0]
    for k in [:6] do
      a := mulEdge a (signEdge (x.testBit k) (y.testBit k))
      if k<3 then a := mulEdge a (signEdge (y.testBit k) (y.testBit (k+3)))
      if k%3<2 then a := mulEdge a (signEdge (y.testBit k) (y.testBit (k+1)))
    sum := (Array.range 6).map fun j => sum[j]!+a[j]!
  return sum.map (· / 64)

-- s*(log s)'=s' with s(0)=1
def logSeries (s : Poly) : Poly := Id.run do
  let mut a : Poly := #[0]
  for j in [:5] do
    let n := j+1
    let mut c : Rat := 0
    for i in [1:n] do
      c := c+(i:Rat)*a[i]!*s[n-i]!
    a := a.push (s[n]!-c/(n:Rat))
  return a

def pairJet : Poly := Id.run do
  let mut v := Array.mkArray 6 (0:Rat)
  for x in [:64] do
    let p := logSeries (twoLayers x)
    let c := signEdge (x.testBit 0) (x.testBit 5)
    v := (Array.range 6).map fun j => v[j]!+c*p[j]!
  return v.map (· /64)

theorem third_diagonal : pairJet = #[0,0,0,0,0,3] := by native_decide
#print axioms third_diagonal
end PairSeries116



