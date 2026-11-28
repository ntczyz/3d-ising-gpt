import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace CausalTriple19

abbrev Bond := Nat × Nat
abbrev Coord := Int × Int × Int
-- 0 O, 1 X, 2 Y, 3 E, 4..8 the two possible lower branches.
def coords : Array Coord :=
  #[(0,0,0),(1,0,0),(0,1,0),(2,0,0),(0,0,-1),(0,1,-1),(1,1,-1),
    (2,1,-1),(2,0,-1)]
def adjacent (p : Bond) : Bool := Id.run do
  let a:=coords[p.1]!
  let b:=coords[p.2]!
  return (a.1-b.1).natAbs+(a.2.1-b.2.1).natAbs+(a.2.2-b.2.2).natAbs==1

def arm (atY : Bool) : List Bond := [(0,1),(0,2),(5,6),(6,7),(7,8),(8,3)] ++
    if atY then [(2,5)] else [(0,4),(4,5)]

theorem cubic : [false,true].all (fun y => ((1,3)::arm y).all adjacent) := by decide

def counts (edges : List Bond) (ports : List Nat) : List Nat := Id.run do
  let mut states : Array (Nat × Nat) := #[(0,0)]
  for (i,j) in edges do
    let old:=states
    for (s,n) in old do states:=states.push (s ^^^ (2^i+2^j),n+1)
  let mask:=ports.foldl (fun s i => s+2^i) 0
  let mut out:=Array.mkArray 16 0
  for (s,n) in states do
    if s==mask then out:=out.set! n (out[n]!+1)
  return out.toList

def pad (l : List Nat) := l ++ List.replicate (16-l.length) 0
def monomial (k : Nat) := pad (List.replicate k 0 ++ [1])

-- Even sum, three old sources, incoming bond, and the OE source all coincide.
theorem sameInputs : [false,true].all (fun y =>
  ([([],0),([0,1],1),([0,2],1),([1,2],2),([1,3],7),([0,3],6)]
    : List (List Nat × Nat)).all (fun (s,k) => counts (arm y) s == monomial k)) := by native_decide
theorem missingFour : counts (arm true) [0,1,2,3]=monomial 6 ∧
    counts (arm false) [0,1,2,3]=monomial 8 := by native_decide

theorem differingUpdate (t : ℝ) (ht : 0<t) (h : t<1) :
    (t+t*t^8)/(1+t*t^7) < (t+t*t^6)/(1+t*t^7) := by
  apply (div_lt_div_right (by positivity)).2
  have hp : 0<t^7*(1-t^2) := mul_pos (by positivity)
    (by nlinarith [mul_pos (by linarith : 0<1-t) (by linarith : 0<1+t)])
  linarith only [hp]

-- Complete open bottom slab with three columns and two rows, top prefix OX,OY.
-- Bottom vertex = x+3y ; top vertex adds 6. All irrelevant top leaves removed.
def rect : List Bond :=
  ((List.range 6).filter (fun i => i%3 < 2)).map (fun i => (i,i+1)) ++
  (List.range 3).map (fun i => (i,i+3)) ++
  [0,1,2,3].map (fun i => (i,i+6)) ++ [(6,7),(6,9)]

theorem rectSources :
    ([([], [1,0,0,0,4,0,5,0,5,0,1]),
      ([7,8],[0,0,0,1,0,2,0,9,0,4]),
      ([6,7],[0,1,0,1,0,6,0,5,0,3]),
      ([7,9],[0,0,1,0,4,0,5,0,6]),
      ([6,9],[0,1,0,1,0,6,0,5,0,3]),
      ([6,8],[0,0,0,0,2,0,7,0,4,0,3]),
      ([8,9],[0,0,0,0,0,5,0,6,0,5]),
      ([6,7,8,9],[0,0,0,0,1,0,6,0,9])] : List (List Nat × List Nat)).all
      (fun (s,l) => counts rect s == pad l) := by native_decide

def Z (t : ℝ) := 1+4*t^4+5*t^6+5*t^8+t^10
def B (t : ℝ) := t^3+2*t^5+9*t^7+4*t^9
def OY (t : ℝ) := t+t^3+6*t^5+5*t^7+3*t^9
def XY (t : ℝ) := t^2+4*t^4+5*t^6+6*t^8

theorem deltaNumX (t : ℝ) :
    t*((2*t^4+7*t^6+4*t^8+3*t^10)*Z t - OY t*B t) =
    t^5*(1-t^2)^2*(3*t^12+13*t^10+18*t^8+17*t^6+6*t^4+6*t^2+1) := by
  unfold Z OY B
  ring
theorem deltaNumD (t : ℝ) :
    t*((5*t^5+6*t^7+5*t^9)*Z t - XY t*B t) =
    t^6*(1-t^2)^2*(5*t^10+17*t^8+15*t^6+15*t^4+8*t^2+4) := by
  unfold Z XY B
  ring
theorem deltaNumY (t : ℝ) :
    t*((t^4+6*t^6+9*t^8)*Z t - OY t*B t) =
    t^7*(1-t^2)^3*(1+t^2)*(3*t^4+2*t^2+3) := by
  unfold Z OY B
  ring

end CausalTriple19
namespace CausalTriple19

theorem oneLayerPairing (t : ℝ) :
    Z t*(t^4+6*t^6+9*t^8) =
    OY t*(5*t^5+6*t^7+5*t^9) + OY t*B t -
    (2*t^4+7*t^6+4*t^8+3*t^10)*XY t := by
  unfold Z OY B XY
  ring

-- Number the two complete lower 3×2 slabs by 4*x+2*y+z, z=0,1.
-- The four active top vertices O,X,Y,E are 12,13,14,15.
def slabEdges : List Bond := Id.run do
  let mut es := #[]
  for i in [:12] do
    if i/4<2 then es:=es.push (i,i+4)
    if (i/2)%2==0 then es:=es.push (i,i+2)
    if i%2==0 then es:=es.push (i,i+1)
    else
      for (k,v) in ([(1,12),(5,13),(3,14),(9,15)] : List Bond) do
        if k==i then es:=es.push (i,v)
  return es.toList++[(12,13),(12,14)]

-- Each mask in paths runs from 0 to a vertex. Each non-tree chord
-- completed by its two tree paths supplies one independent cycle.
def spanning := Id.run do
  let mut paths : Array (Option Nat) := (Array.mkArray 16 none).set! 0 (some 0)
  let mut used : Nat := 0
  let es:=slabEdges.toArray
  for _ in [:16] do
    for k in [:es.size] do
      let (u,v):=es[k]!
      match paths[u]!, paths[v]! with
      | some m, none => paths:=paths.set! v (some (m ^^^ 2^k)); used:=used+2^k
      | none, some m => paths:=paths.set! u (some (m ^^^ 2^k)); used:=used+2^k
      | _, _ => pure ()
  let full:=paths.map (fun m => m.getD 0)
  let mut even:=#[0]
  for k in [:es.size] do
    if !(used.testBit k) then
      let (u,v):=es[k]!
      let circuit:=(full[u]! ^^^ full[v]!) ^^^ 2^k
      let old:=even
      for m in old do even:=even.push (m ^^^ circuit)
  return (full,even,used)

def boundary (m : Nat) : Nat :=
  slabEdges.enum.foldl (fun s (k,u,v) => if m.testBit k then s ^^^ (2^u+2^v) else s) 0

theorem cycleAudit : Bool.and
    ((List.range 16).all (fun i => boundary (spanning.1[i]!) == (1 ^^^ 2^i))) (
    spanning.2.1.size==2048 && spanning.2.1.all (fun m => boundary m==0) &&
    ((spanning.2.1.toList.map (fun m => m &&& ((2^26-1) ^^^ spanning.2.2))).eraseDups.length==2048)) := by
  native_decide

abbrev Coeff := Array Int
def signature (ports : List Nat) : Coeff := Id.run do
  let (paths,even,_):=spanning
  let path:=ports.foldl (fun m v => m ^^^ paths[v]!) 0
  let mut a:=Array.mkArray 53 (0:Int)
  for m in even do
    let n:=((List.range 26).filter (m ^^^ path).testBit).length
    a:=a.set! n (a[n]!+1)
  return a

def times (a b : Coeff) : Coeff := Id.run do
  let mut c:=Array.mkArray 53 (0:Int)
  for i in [:a.size] do
    for j in [:min b.size (53-i)] do c:=c.set! (i+j) (c[i+j]!+a[i]!*b[j]!)
  return c

def defect (negative : Nat) : Coeff := Id.run do
  let p:=times (signature []) (signature [12,13,14,15])
  let pairs:=[([12,13],[14,15]),([12,14],[13,15]),([12,15],[13,14])]
  let q : List Coeff := pairs.map (fun (a,b) => times (signature a) (signature b))
  let neg : Coeff := q[negative]!
  return ((List.range 53).map (fun (i : Nat) =>
    (p[i]! : Int) - (q.map (fun v => v[i]!)).sum + 2*(neg[i]! : Int))).toArray

def expected := Id.run do
  let mut a : Coeff := #[0,0,0,0,0,0,0,0,0,0,2]
  for _ in [:9] do a:=times a #[1,0,-1]
  for _ in [:2] do a:=times a #[1,0,1]
  return times a #[1,0,8,0,5,0,2]

theorem twoLayerPairing :
    defect 2 = expected ∧ (defect 0)[6]! = 6 ∧ (defect 1)[4]! = 2 := by native_decide

end CausalTriple19



namespace CausalTriple19

def adj (v : Nat) := slabEdges.filterMap (fun (i,j) =>
  if i==v then some j else if j==v then some i else none)

def walks (dest : Nat) (banned : List Nat) (tip : Nat) : Nat → List (List Nat)
  | 0 => if tip==dest then [[tip]] else []
  | n+1 => if tip==dest then [[tip]] else
    (((adj tip).filter (fun j => !(banned.contains j))).bind (fun j =>
      (walks dest (tip::banned) j n).map (tip::·)))

def crossings :=
  (walks 15 [13,14] 12 8).bind (fun a =>
    (walks 14 a 13 (11-a.length)).map (fun b => (a,b)))

theorem uniqueFirstCrossing : crossings =
    [([12,1,0,4,8,9,15],[13,5,7,3,14])] := by native_decide
end CausalTriple19
