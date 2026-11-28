import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace TripleRibbon13b
abbrev M := Array (Array Nat)
def p : Nat := 1009
def tab {α : Type} (n : Nat) (f : Nat → α) := ((List.range n).map f).toArray
def mm (x y : M) : M := tab x.size fun i => tab y[0]!.size fun j =>
  ((List.range y.size).foldl (fun a k => a+((x[i]!)[k]!)*((y[k]!)[j]!)) 0)%p
def eye (n : Nat) : M := tab n fun i => tab n fun j => if i=j then 1 else 0
def masks (n : Nat) := ((List.range (2^n)).filter fun s =>
  ((List.range n).filter s.testBit).length%2==0).toArray
def lay (l r : Nat) (es : List (Nat × Nat)) : M := Id.run do
  let size := 2^(l+r)
  let mut v := (Array.mkArray size 0).set! 0 1
  for (i,j) in es do
    let b := 2^i+2^(l+j)
    v := tab size fun k => (41*v[k]!+9*v[k ^^^ b]!)%p
  return (masks l).map fun a => (masks r).map fun b => v[a+b*2^l]!
def product (ls : List M) := ls.foldl mm (eye 16)
def s0 := lay 5 7 [(0,0),(0,1),(0,2),(1,1),(1,3),(2,3),(2,6),(3,3),(3,4),(4,5),(4,6)]
def s1 := lay 7 5 [(0,0),(1,0),(1,1),(2,3),(3,1),(3,2),(3,4),(4,2),(5,3),(6,3),(6,4)]
def s2 := lay 5 7 [(0,0),(0,1),(1,1),(1,4),(2,2),(2,3),(2,5),(3,4),(3,6),(4,4),(4,5)]
def s3 := lay 7 5 [(0,0),(1,0),(1,1),(2,0),(3,3),(4,1),(4,2),(4,4),(5,2),(5,3),(6,4)]
def s4 := lay 5 7 [(0,0),(0,1),(1,1),(1,3),(2,1),(2,2),(3,2),(3,5),(4,3),(4,4),(4,6)]
def s5 := lay 7 5 [(0,0),(1,0),(1,1),(1,2),(2,1),(2,3),(3,2),(3,4),(4,3),(5,3),(6,4)]
def s6 := lay 7 7 [(0,0),(1,0),(1,2),(2,0),(3,1),(3,4),(4,2),(4,3),(4,5),(5,3),(5,4),(5,6),(6,5)]
def s7 := lay 7 7 [(0,0),(0,1),(0,2),(1,1),(1,3),(2,5),(3,3),(3,6),(4,3),(4,4),(5,5),(5,6),(6,6)]
def s8 := lay 7 7 [(0,0),(0,2),(1,0),(1,1),(1,3),(2,5),(3,3),(3,4),(3,6),(4,4),(5,5),(6,5),(6,6)]
def s9 := lay 7 7 [(0,0),(0,1),(1,2),(2,1),(2,3),(3,1),(3,2),(4,2),(4,5),(5,3),(5,4),(5,6),(6,5)]
def s10 := lay 7 7 [(0,0),(1,0),(1,1),(1,3),(2,1),(2,4),(3,2),(3,3),(3,5),(4,4),(5,4),(6,5),(6,6)]
def s11 := lay 7 7 [(0,0),(0,1),(1,0),(2,1),(3,1),(3,4),(4,2),(4,3),(4,5),(5,4),(5,6),(6,4),(6,5)]
def A := product [s0,s1,s2,s3,s4,s5,s0,s1,s2,s3,s4,s5]
def B := product [s0,s1,s2,s6,s7,s8,s9,s10,s11,s3,s4,s5]
def hankel (x : M) : M := Id.run do
  let mut y := eye 16
  let mut seq := #[]
  for _ in [:31] do
    seq := seq.push (((List.range 16).foldl (fun s i => s+(y[i]!)[i]!) 0)%p)
    y := mm y x
  return tab 16 fun i => tab 16 fun j => seq[i+j]!

-- The elimination produces a candidate only; the theorem checks its product.
def candidate (x : M) : M := Id.run do
  let mut a := x
  let mut b := eye 16
  for j in [:16] do
    let piv := ((List.range 16).find? fun i => j≤i && (a[i]!)[j]! != 0).getD j
    a := (a.set! j a[piv]!).set! piv a[j]!
    b := (b.set! j b[piv]!).set! piv b[j]!
    let z := ((a[j]!)[j]!)^1007 % p
    let ar := a[j]!.map fun h => h*z%p
    let br := b[j]!.map fun h => h*z%p
    a := a.set! j ar; b := b.set! j br
    for i in [:16] do
      if i != j then
        let v := (a[i]!)[j]!
        a := a.set! i (tab 16 fun k => ((a[i]!)[k]!+(p-v)*ar[k]!)%p)
        b := b.set! i (tab 16 fun k => ((b[i]!)[k]!+(p-v)*br[k]!)%p)
  return b
theorem certificates : ([A,B,hankel A,hankel B].all fun x =>
    mm x (candidate x) == eye 16) = true := by native_decide
end TripleRibbon13b
