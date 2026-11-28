import Mathlib.Tactic.Ring

namespace CausalWidth21

abbrev P := Array Int
abbrev A := Array P
def lim := 68
def constant (n : Int) : P := (Array.mkArray lim (0:Int)).set! 0 n
def vac (w : Nat) : A := (Array.mkArray (2^(3*w)) (constant 0)).set! 0 (constant 1)
def shift (p : P) (n : Nat) : P := Id.run do
  let mut out:=constant 0
  for k in [:lim-n] do out:=out.set! (k+n) p[k]!
  return out
def sum (a b : P) (c : Int) : P := Id.run do
  let mut out:=a
  for k in [:lim] do out:=out.set! k (a[k]!+c*b[k]!)
  return out
def times (a b : P) : P := Id.run do
  let mut out:=constant 0
  for i in [:lim] do
    if a[i]! != 0 then
      for j in [:lim-i] do out:=out.set! (i+j) (out[i+j]!+a[i]!*b[j]!)
  return out
def edge (a : A) (i j : Nat) : A := Id.run do
  let mut c:=a
  for s in [:a.size] do
    let p:=a[s]!
    let q:=a[s ^^^ (2^i+2^j)]!
    let mut v:=p
    for k in [1:lim] do v:=v.set! k (p[k]!+q[k-1]!)
    c:=c.set! s v
  return c
def vert (a : A) (w src : Nat) : A := Id.run do
  let mut c:=a
  for s in [:a.size] do
    c:=c.set! s (shift a[s ^^^ src]! ((List.range (3*w)).filter s.testBit).length)
  return c
def sheet (a : A) (w : Nat) : A :=
  let row:=((List.range (3*w)).filter (fun i => i%3<2)).map (fun i => (i,i+1))
  let col:=(List.range (3*(w-1))).map (fun i => (i,i+3))
  (row++col).foldl (fun v (i,j) => edge v i j) a
def advance (a : A) (w : Nat) := sheet (vert a w 0) w

def ports := [0,3,9,6,12,5,10,15]
def nd (s : P × P × P × P × P × P × P × P) : P × P :=
  let (z,ox,oy,xe,ye,oe,xy,q):=s
  let n:=sum (sum (sum (times z q) (times ox ye) (-1))
    (times oy xe) (-1)) (times oe xy) 1
  (shift n 1,times z (sum z (shift xe 1) 1))
def readND (f : Nat → P) := nd (f 0,f 3,f 9,f 6,f 12,f 5,f 10,f 15)

def lastRow (a : A) (h : Nat) : P × P := Id.run do
  let p:=sheet (vert a h 0) h
  let q:=sheet (vert a h 1) h
  let base:=fun s : Nat => (if s<8 then p else q)[s%8]!
  let f:=fun s =>
    ([((0:Nat),0),(3,1),(9,1),(10,2)] : List (Nat × Nat)).foldl (fun v (m,k) =>
      let j:=s ^^^ m
      sum v (shift (base j) (k+((List.range 4).filter j.testBit).length)) 1) (constant 0)
  return readND f

def rowAudit (h : Nat) := Id.run do
  let mut a:=advance (vac h) h
  let mut prev:=lastRow a h
  for r in [3:30] do
    a:=advance a h
    let cur:=lastRow a h
    let cross:=sum (times cur.1 prev.2) (times prev.1 cur.2) (-1)
    let k:=2*r+7
    if !(List.range k).all (fun n => cross[n]! == 0) then return false
    if cross[k]! != 2 || cross[k+1]! != 0 then return false
    let z:Int:=r
    if cross[k+2]! != 22*z*(z-3)+(if h==2 then 54 else 60) then return false
    prev:=cur
  return true

theorem widthChecks : rowAudit 2 && rowAudit 3 := by native_decide

def atDepth (w h : Nat) := Id.run do
  let mut a:=vac w
  for _ in [:h] do a:=advance a w
  let f:=edge (edge (vert a w 0) 0 1) 0 3
  return readND (fun s => f[s]!)

def infinitePrefixAudit := Id.run do
  let (n,d):=atDepth 3 12
  let (b,c):=atDepth 2 12
  let cross:=sum (times n c) (times b d) (-1)
  let target := [(13,2),(15,60),(17,342),(19,-680),(21,-29720)].foldl
    (fun p (k,v) => p.set! k v) (constant 0)
  let rem:=sum cross (times target (times d c)) (-1)
  return (List.range 23).all (fun k => rem[k]! == 0)

theorem stripDifference : infinitePrefixAudit = true := by native_decide

end CausalWidth21
namespace CausalWidth21

-- If Y has only its incident OY bond, its moments are t times O's moments.
theorem deleteOddSector {R : Type*} [CommRing R] (t b ox oe : R) :
    t*b - (ox*(t*oe) + t*b - oe*(t*ox)) = 0 := by ring

def twoReadouts := Id.run do
  for h in [2:4] do
    let mut a:=advance (vac h) h
    for r in [2:4] do
      if lastRow a h != atDepth r h then return false
      a:=advance a h
  return true

theorem rotateCheck : twoReadouts = true := by native_decide
end CausalWidth21
