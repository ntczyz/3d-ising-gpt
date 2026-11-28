import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
namespace WordRibbon12b
abbrev P := Array Int
abbrev M := Array (Array P)
abbrev E := List (Nat × Nat)
def tab {α : Type} (n : Nat) (f : Nat → α) := ((List.range n).map f).toArray
def coef (p : P) (i : Nat) : Int := p.getD i 0
def plus (p q : P) := tab (max p.size q.size) fun i => coef p i + coef q i
def sub (p q : P) := tab (max p.size q.size) fun i => coef p i - coef q i
def mul (p q : P) : P := Id.run do
  if p.size=0 || q.size=0 then return #[]
  let mut c := Array.mkArray (p.size+q.size-1) (0:Int)
  for i in [:p.size] do
    if p[i]! != 0 then
      for j in [:q.size] do
        c := c.set! (i+j) (c[i+j]!+p[i]!*q[j]!)
  return c
def masks (n : Nat) := ((List.range (2^n)).filter fun a =>
  (((List.range n).filter a.testBit).length%2)==0).toArray
def lay (l r : Nat) (edges : E) : M := Id.run do
  let mut terms := #[(0,0,0)]
  for (i,j) in edges do
    let old := terms
    for (a,b,k) in old do terms := terms.push (a ^^^ 2^i,b ^^^ 2^j,k+1)
  let mut c := Array.mkArray (2^l) (Array.mkArray (2^r) (Array.mkArray (edges.length+1) (0:Int)))
  for (a,b,k) in terms do
    let row := c[a]!
    let cell := row[b]!
    c := c.set! a (row.set! b (cell.set! k (cell[k]!+1)))
  return (masks l).map fun a => (masks r).map fun b => (c[a]!)[b]!
def mm (x y : M) := tab x.size fun i => tab y[0]!.size fun j =>
  (List.range y.size).foldl (fun p k => plus p (mul ((x[i]!)[k]!) ((y[k]!)[j]!))) #[]
def a0 := lay 4 3 [(0,0),(1,0),(1,1),(2,1),(2,2),(3,2)]
def a1 := lay 3 5 [(0,0),(0,1),(0,2),(1,4),(2,3),(2,4)]
def a2 := lay 5 3 [(0,0),(1,0),(1,1),(2,2),(3,2),(4,2)]
def a3 := lay 3 4 [(0,0),(0,1),(1,1),(1,2),(2,2),(2,3)]
def a4 := lay 4 4 [(0,0),(1,0),(1,1),(2,1),(2,2),(2,3),(3,3)]
def a5 := lay 4 4 [(0,0),(0,1),(1,1),(1,2),(2,1),(3,2),(3,3)]
def b5 := lay 3 5 [(0,0),(0,1),(0,2),(1,3),(2,3),(2,4)]
def b6 := lay 5 3 [(0,0),(0,1),(1,0),(2,2),(3,2),(4,2)]
def b8 := lay 4 4 [(0,0),(1,0),(1,2),(2,1),(2,2),(2,3),(3,3)]
def b9 := lay 4 4 [(0,0),(0,1),(1,1),(2,1),(2,2),(3,2),(3,3)]
def prefixM := mm (mm a0 a1) a2
def U := prefixM.map (fun row => #[row[0]!,row[2]!])
def scale : P := #[2,0,0,0,2]
def V : M := #[#[scale,#[0,0,2,0,2],#[],#[]],#[#[],#[],scale,#[1,0,1,0,1,0,1]]]
def same (p q : P) := (List.range (max p.size q.size)).all fun i => coef p i == coef q i
theorem common_image : ((List.range 8).all fun i => (List.range 4).all fun j =>
    same (((mm U V)[i]!)[j]!) (mul scale ((prefixM[i]!)[j]!))) = true := by native_decide
def comp (ls : List M) := mm (ls.foldl mm V) U
def A := comp [a3,a4,a5,a0,a1,a2,a3,a4,a5]
def B := comp [a3,a0,b5,b6,a3,b8,b9,a4,a5]
def delta : P := Id.run do
  let f := mm A B
  let g := mm B A
  let d := fun (i j : Nat) => sub ((f[i]!)[j]!) ((g[i]!)[j]!)
  return sub (mul (d 0 0) (d 1 1)) (mul (d 0 1) (d 1 0))
def homogenize (p : P) (d : Nat) : P := Id.run do
  let mut ans := Array.mkArray (d+1) (0:Int)
  for i in [:d+1] do
    let mut choose : Nat := 1
    for k in [:d-i+1] do
      ans := ans.set! (i+k) (ans[i+k]! + coef p i * choose)
      choose := choose*(d-i-k)/(k+1)
  return ans
def orderCheck : Bool := Id.run do
  let p := delta
  if !((List.range p.size).all fun i => decide (i≤272) || coef p i==0) then return false
  let h := homogenize p 272
  return (List.range 273).all fun i =>
    if 20≤i && i≤261 then decide (h[i]!<0) else (h[i]! == 0)
theorem all_temperature_coefficients : orderCheck=true := by native_decide

structure Two where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
def product (s t : Two) : Two :=
  ⟨s.a*t.a+s.b*t.c,s.a*t.b+s.b*t.d,s.c*t.a+s.d*t.c,s.c*t.b+s.d*t.d⟩
def minus (s t : Two) : Two := ⟨s.a-t.a,s.b-t.b,s.c-t.c,s.d-t.d⟩
def tr (s : Two) := s.a+s.d
def det (s : Two) := s.a*s.d-s.b*s.c
theorem order_trace (s t : Two) :
    tr (product (product s s) (product t t)) - tr (product (product s t) (product s t)) =
    det (minus (product s t) (product t s)) := by simp [tr,det,minus,product]; ring
theorem fib_trace (s t : Two) : tr (product (product s t) s) =
    tr (product s t) * tr s - det s * tr t := by simp [tr,det,product]; ring
theorem det_product (s t : Two) : det (product s t) = det s * det t := by
  simp [det,product]; ring
end WordRibbon12b
