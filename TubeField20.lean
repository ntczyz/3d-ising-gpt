import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace TubeField20
abbrev IV := Array Int
def tab {α} (n : Nat) (f : Nat → α) : Array α := ((List.range n).map f).toArray
def conv (u v : IV) : IV := tab (u.size+v.size-1) fun k =>
  (List.range (k+1)).foldl (fun a i => a+u.getD i 0*v.getD (k-i) 0) 0
def mulF (p : Nat) (f u v : IV) : IV := Id.run do
  let d := f.size-1
  let mut z := conv u v
  for k in [:d-1] do
    let j := 2*d-2-k
    let b := z[j]! % (p:Int)
    for i in [:d] do
      z := z.set! (j-d+i) ((z[j-d+i]! - b*f[i]!) % (p:Int))
  return tab d fun i => z[i]! % (p:Int)
def f : IV := #[88,81,0,58,88,84,63,77,28,61,78,79,0,3,1]
def v : IV := #[93,88,1,42,45,57,45,16,95,18,97,33,30,3]
def one : IV := #[1,0,0,0,0,0,0,0,0,0,0,0,0,0]
def x : IV := #[0,1,0,0,0,0,0,0,0,0,0,0,0,0]
def mul := mulF 109 f
def sub (a b : IV) := a.zipWith b fun i j => (i-j)%109
def add (a b : IV) := a.zipWith b fun i j => (i+j)%109
def scale (a : IV) (i : Int) := a.map fun v => (v*i)%109
def powMod (u : IV) (n : Nat) : IV := Id.run do
  let mut a := one
  let mut b := u
  for k in [:n.log2+1] do
    if n.testBit k then a := mul a b
    b := mul b b
  return a
def cap : Array IV := #[
 #[29,33,50,65,61,22,49,34,37,51,55,83,26,97],
 #[15,65,104,89,37,102,33,67,91,70,90,26,5,97],
 #[38,13,59,24,81,92,51,16,94,7,3,107,84,97],
 #[11,44,40,66,60,104,14,104,93,50,79,57,70,97],
 #[38,61,96,6,3,5,32,64,76,40,93,108,51,97],
 #[11,76,45,5,102,104,47,87,86,82,36,13,40,97],
 #[50,53,69,87,13,66,94,55,4,30,35,38,0,97],
 #[32,41,101,68,4,12,60,94,21,41,92,24,71,97]].map Array.reverse
def den := mul cap[0]! (add (scale cap[0]! 41) (scale cap[5]! 9))
def num := scale (add (sub (sub (mul cap[1]! cap[0]!) (mul cap[2]! cap[3]!))
    (mul cap[4]! cap[5]!)) (mul cap[6]! cap[7]!)) 9
theorem prime : Nat.Prime 109 := by decide
-- Rabin test: x^(p^14)=x, and both differences are units in the quotient.
theorem irreducibilityChecks :
    powMod x (109^14)=x ∧
    powMod (sub (powMod x (109^7)) x) (109^14-1)=one ∧
    powMod (sub (powMod x (109^2)) x) (109^14-1)=one := by native_decide
theorem correctionDegreeChecks : mul v den=num ∧ powMod den (109^14-1)=one ∧
    powMod v (109^7)≠v ∧ powMod v (109^2)≠v := by native_decide
def groups : Array (List Nat) := #[[0],[1,4,8,31],[2,16],[3,6,15,24],[5,23],[7],[9,27],
    [10,17,20,29],[11,25],[12,30],[13,19,22,26],[14,28],[18],[21]]
def flat : List (Nat × Nat) := [(0,1),(1,2),(3,4),(4,5),(0,3),(1,4),(2,5)]
def bits (s : Nat) := ((List.range 6).filter s.testBit).length
def w (n k : Nat) : Int := (25^(n-k)*16^k : Nat)
def hor (s : Nat) := w 7 ((flat.filter fun (i,j) => s.testBit i != s.testBit j).length)
def entry (s v : Nat) :=
  let d := bits (s ^^^ v)
  hor v * (w 6 d + w 6 (6-d))
def mat : Array IV := groups.map fun g => groups.map fun h =>
    (h.foldl (fun z v => z+entry g.head! v) 0)%109
def source : Array Nat := #[0,15,3,12,5,10,9,6]
def top (s k : Nat) :=
  let corners := #[0,1,3,2]
  let lo := ((List.range 4).filter fun i => s.testBit corners[i]! != k.testBit i).length
  let ht := ([1,2].filter fun i => k.testBit 0 != k.testBit i).length
  w 6 (lo+ht)
def caps : Array IV := groups.map fun g => source.map fun mask =>
    ((4/g.length : Nat) : Int)*(g.foldl (fun z s => z+ (List.range 16).foldl
      (fun a k => a + (if bits (k &&& mask)%2=0 then top s k else -(top s k))) 0) 0)%109
def dot (a : IV) (b : Array IV) (j : Nat) :=
    ((List.range a.size).foldl (fun z i => z+a[i]!*(b[i]!)[j]!) 0)%109
def geometry : Bool := Id.run do
  let mut row := one
  for k in [:14] do
    for j in [:8] do
      if dot row caps j != (cap[j]!)[13-k]! then return false
    row := tab 14 fun j => (dot row mat j + if j=0 then f[13-k]! else 0)%109
  return row.all (·==0)
theorem geometryCheck : geometry=true := by native_decide
end TubeField20


