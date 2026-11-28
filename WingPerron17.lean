import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace WingPerron17
abbrev V := Array Nat
abbrev M := Array V
def tab {α} (n : Nat) (f : Nat → α) := ((List.range n).map f).toArray
def mm (x y : M) : M := tab x.size fun i => tab y[0]!.size fun j =>
  (List.range y.size).foldl (fun a k => a+((x[i]!)[k]!)*((y[k]!)[j]!)) 0
def mv (x : M) (v : V) := x.map fun row => (row.zipWith v (·*·)).foldl (·+·) 0
def mask (n : Nat) := ((List.range (2^n)).filter fun s =>
  ((List.range n).filter s.testBit).length%2==0).toArray
def layer (l r : Nat) (edges : List (Nat × Nat)) : M := Id.run do
  let size := 2^(l+r)
  let mut h := (Array.mkArray size 0).set! 0 1
  for (i,j) in edges do
    let b := 2^i+2^(l+j)
    h := tab size fun k => 41*h[k]!+9*h[k ^^^ b]!
  return (mask l).map fun x => (mask r).map fun y => h[x+y*2^l]!
def product (ls : List M) := ls.foldl mm (tab 16 fun i => tab 16 fun j => if i=j then 1 else 0)
def s0 := layer 5 8 [(0,0),(0,1),(0,2),(1,4),(2,3),(2,4),(2,5),(3,7),(4,6),(4,7)]
def s1 := layer 8 5 [(0,0),(1,0),(1,1),(2,2),(3,2),(4,2),(4,3),(5,4),(6,4),(7,4)]
def s2 := layer 5 6 [(0,0),(0,1),(1,1),(1,2),(2,2),(2,3),(3,3),(3,4),(4,4),(4,5)]
def s3 := layer 6 7 [(0,0),(1,0),(1,1),(2,1),(2,2),(2,3),(3,3),(3,4),(4,4),(4,5),(4,6),(5,6)]
def s4 := layer 7 6 [(0,0),(0,1),(1,1),(1,2),(2,1),(3,2),(3,3),(4,3),(4,4),(5,3),(6,4),(6,5)]
def s5 := layer 6 5 [(0,0),(1,0),(1,1),(2,1),(2,2),(3,2),(3,3),(4,3),(4,4),(5,4)]
def s6 := layer 5 8 [(0,0),(0,1),(0,2),(1,3),(2,3),(2,4),(2,5),(3,6),(4,6),(4,7)]
def s7 := layer 8 5 [(0,0),(0,1),(1,0),(2,2),(3,2),(3,3),(4,2),(5,4),(6,4),(7,4)]
def s8 := layer 6 7 [(0,0),(1,0),(1,2),(2,1),(2,2),(2,3),(3,3),(3,5),(4,4),(4,5),(4,6),(5,6)]
def s9 := layer 7 6 [(0,0),(0,1),(1,1),(2,1),(2,2),(3,2),(3,3),(4,3),(5,3),(5,4),(6,4),(6,5)]
def A := product [s0,s1,s2,s3,s4,s5,s0,s1,s2,s3,s4,s5]
def B := product [s0,s1,s2,s5,s6,s7,s2,s8,s9,s3,s4,s5]
abbrev Q := Nat × Nat
def ltq (x y : Q) := decide (x.1*y.2<y.1*x.2)
def times (x y : Q) : Q := (x.1*y.1,x.2*y.2)
def ratio (x y : Q) : Q := (x.1*y.2,x.2*y.1)
def witness (x : M) := let a := mv x (Array.mkArray 16 1); mv x (mv x a)
def bounds (m : M) (v w : V) : Q × Q := Id.run do
  let rates := (mv m v).zipWith w Prod.mk
  let lo := rates.foldl (fun a b => if ltq a b then a else b) rates[0]!
  let hi := rates.foldl (fun a b => if ltq a b then b else a) rates[0]!
  return (lo,hi)
def test : Bool := Id.run do
  let x := A; let y := B; let z := mm x y
  let v := witness x; let w := witness y; let u := witness z
  let (xl,xh) := bounds x v v; let (yl,yh) := bounds y w w
  let (zl,zh) := bounds z u u
  let epslo : Q := (10^15+774094,10^15)
  let epshi : Q := (10^15+774096,10^15)
  let prodLower := ratio zl (times xh yh)
  let prodUpper := ratio zh (times xl yl)
  let m := mm (mm x x) (mm y y); let n := mm z z
  let vmax := witness m; let vmin := witness n
  let om := bounds m vmax vmax; let other :=  bounds n vmin vmin
  let allPos := [v,w,u,vmax,vmin].all fun a => a.all fun b => decide (0<b)
  let transition := [(x,v,v),(x,w,v),(y,v,w),(y,w,w)].all fun (q,i,j) =>
    let (lo,hi) := bounds q i j
    decide (0<lo.1) && ltq (ratio hi lo) (10^12+14,10^12)
  return allPos && ltq epslo prodLower && ltq prodUpper epshi &&
    ltq om.2 other.1 && transition
theorem exact_witnesses : test=true := by native_decide
end WingPerron17

