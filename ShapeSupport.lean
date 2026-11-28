import Mathlib.Tactic.Ring

namespace ShapeSupport
-- The eight binary xyz coordinates of the vertices of one elementary cube.
def bonds : List (Nat × Nat) := (List.range 8).bind fun v =>
  ((List.range 3).filter (fun i => !(v.testBit i))).map (fun i => (v,v+2^i))
def selected (s : Nat) := ((List.range 12).filter s.testBit).map fun i => bonds[i]!
def degree (es : List (Nat × Nat)) (v : Nat) :=
  (es.filter (fun e => e.1==v || e.2==v)).length
def spanningEven (es : List (Nat × Nat)) :=
  (List.range 8).all fun v => degree es v == 2
def flood (es : List (Nat × Nat)) (seen : Nat) :=
  es.foldl (fun out e =>
    if seen.testBit e.1 || seen.testBit e.2 then out ||| 2^e.1 ||| 2^e.2 else out) seen
def connected (es : List (Nat × Nat)) :=
  ((List.range 7).foldl (fun seen _ => flood es seen) 1)==255
def allGraphs := ((List.range 4096).map selected).filter spanningEven
theorem cube_support : bonds.length=12 ∧ allGraphs.length=9 ∧
    (allGraphs.filter connected).length=6 ∧ allGraphs.all (fun es => es.length==8) := by
  native_decide
end ShapeSupport

namespace MixedContacts
abbrev P := Int × Int × Int
def root : P := (0,0,0)
def dirs : List P := [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
def add (p q : P) : P := (p.1+q.1,p.2.1+q.2.1,p.2.2+q.2.2)
-- Fix the contact at zero. At closure keep one of the two orientations
-- by sorting the indices of its two incident directions.
def walks (start : Nat) : Nat → P → List P → List (List P)
  | 0,p,seen => if ((List.range 6).any fun j => decide (start<j) && dirs[j]! == p)
      then [seen] else []
  | n+1,p,seen => dirs.bind fun d =>
      let q := add p d
      if q==root || seen.contains q then [] else walks start n q (q::seen)
def cycles (length : Nat) := (List.range 6).bind fun i =>
  walks i (length-2) dirs[i]! [dirs[i]!]
def nContacts := ((cycles 4).map fun s =>
  ((cycles 6).filter fun h => !(s.any fun p => h.contains p)).length).foldl (·+·) 0
theorem density : (cycles 4).length=12 ∧ (cycles 6).length=132 ∧ nContacts=576 := by
  native_decide
end MixedContacts

namespace MixedContacts
def isolatedPairs (a b : List (List P)) : Nat :=
  (a.map fun s => (b.filter fun h => !(s.any fun p => h.contains p)).length).foldl (·+·) 0
theorem twelveEdgeContacts :
    (cycles 8).length = 1656 ∧ isolatedPairs (cycles 4) (cycles 8) = 6672 ∧
    isolatedPairs (cycles 6) (cycles 6) = 2 * 2634 := by native_decide
end MixedContacts

