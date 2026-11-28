import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

namespace FKThree23

-- x is even-vacuum mass, y is total mass of the three equivalent active pairs.
def merged (a : ℝ) (p : ℝ × ℝ) :=
  (p.1+a*p.2,3*a^2*p.1+(a+2*a^2)*p.2)
theorem allStraight (a : ℝ) (p : ℝ × ℝ) :
    (merged a (merged a p)).1 = (1+a+2*a^2)*(merged a p).1-
    (a+2*a^2-3*a^3)*p.1 := by simp [merged]; ring

-- Equal incoming parity and equal outgoing parity imply tooth mask p XOR q.
def masks := [0,3,5,6]
def bits (s : Nat) := ((List.range 3).filter s.testBit).length
theorem uniqueTeeth : masks.all (fun p => masks.all (fun q =>
    ((List.range 8).filter (fun u => p ^^^ u == q)) == [p ^^^ q] &&
    ((p ^^^ q).testBit 0 != (p ^^^ q).testBit 1) == (p ^^^ q).testBit 2)) := by native_decide

-- determinant of the restricted Krylov columns once the vacuum is removed.
def det3 (a b c d e f g h i : ℝ) := a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
theorem vandermonde (b g k l x y z : ℝ) :
    det3 b (k+b*g*x) (l+g*k*x+b*g^2*x^2)
         b (k+b*g*y) (l+g*k*y+b*g^2*y^2)
         b (k+b*g*z) (l+g*k*z+b*g^2*z^2) =
    b^3*g^3*(y-x)*(z-x)*(z-y) := by unfold det3; ring
theorem variance (x y z : ℝ) :
    (x+y+z)*(x^3+y^3+z^3)-(x^2+y^2+z^2)^2 =
    x*y*(x-y)^2+x*z*(x-z)^2+y*z*(y-z)^2 := by ring

-- Independent exact Hankel minors of the length sequence, polynomial in t.
abbrev P := Array Int
def cap := 121
def poly (c : Int) : P := (Array.mkArray cap (0:Int)).set! 0 c
def shift (a : P) (n : Nat) : P := Id.run do
  let mut out:=poly 0
  for i in [:cap-n] do out:=out.set! (i+n) a[i]!
  return out
def plus (a b : P) (s : Int) := a.zipWith b (fun x y => x+s*y)
def times (a b : P) : P := Id.run do
  let mut c:=poly 0
  for i in [:cap] do
    if a[i]! != 0 then
      for j in [:cap-i] do c:=c.set! (i+j) (c[i+j]!+a[i]!*b[j]!)
  return c
def moments (lengths : Array Nat) := Id.run do
  let m:=masks.toArray
  let mut a:=#[poly 1,poly 0,poly 0,poly 0]
  let mut seq:=#[a[0]!]
  for _ in [:6] do
    let mut v:=Array.mkArray 4 (poly 0)
    for i in [:4] do
      for j in [:4] do
        let p:=m[i]!
        let q:=m[j]!
        let n:=(List.range 3).foldl (fun s k => if q.testBit k then s+lengths[k]! else s)
          (bits (p ^^^ q))
        v:=v.set! j (plus v[j]! (shift a[i]! n) 1)
    a:=v
    seq:=seq.push a[0]!
  return seq

def minor (lengths : Array Nat) (size : Nat) := Id.run do
  let seq:=moments lengths
  let mut out:=poly 0
  for p in (List.range size).permutations do
    let mut term:=poly 1
    let mut inv:=0
    for (i,j) in p.enum do
      term:=times term seq[i+j]!
      inv:=inv+((p.drop (i+1)).filter (fun k => k<j)).length
    out:=plus out term (if inv%2==0 then 1 else -1)
  return out

def factor (n : Nat) (c : Int) := plus (poly 1) (shift (poly 1) n) c
def power (a : P) (n : Nat) := (List.range n).foldl (fun p _ => times p a) (poly 1)
theorem hankelExamples :
    minor #[1,1,3] 3 = shift (times (poly 2) (power (factor 2 (-1)) 4)) 18 ∧
    minor #[1,3,5] 4 = shift (times (power (factor 2 (-1)) 12) (power (factor 2 1) 2)) 58 := by
  native_decide

-- The four single-column coordinates exhaust the four translation classes.
def footprint : List (Int × Int) := [(0,0),(-1,0),(1,0),(0,1)]
theorem tile : ∀ (y z : Fin 4), (footprint.filter (fun (u,v) =>
    (((y.val:Int)-u)+2*((z.val:Int)-v))%4 == 0)).length=1 := by decide

end FKThree23

