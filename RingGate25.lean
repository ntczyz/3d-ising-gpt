import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace RingGate25
-- 3x3 vertices in row-major order. The first eight edges are the perimeter.
def edges : List (Nat × Nat) :=
  [(0,1),(1,2),(2,5),(5,8),(8,7),(7,6),(6,3),(3,0),(4,1),(4,3),(4,5),(4,7)]
def active (i : Nat) := i != 4
def admissible (mask : Nat) : Bool :=
  (List.range 12).all (fun j => !(mask.testBit j) ||
      (active edges[j]!.1 == active edges[j]!.2)) &&
  (List.range 9).all (fun i =>
    ((List.range 12).filter (fun j => mask.testBit j &&
      (edges[j]!.1 == i || edges[j]!.2 == i))).length % 2 == 0)
theorem only_ring : (List.range 4096).filter admissible = [0,255] := by native_decide
def faces : List (List Nat) := [[0,1,4,3],[1,2,5,4],[3,4,7,6],[4,5,8,7]]
theorem gates_off : faces.all (fun f => !(f.all active) && f.any active) := by native_decide
-- On a checkerboard (odd row width) every edge joins opposite bit values.
theorem checkerboard : edges.all (fun e => e.1%2 != e.2%2) &&
    faces.all (fun f => f.any (fun i => i%2==1) && f.any (fun i => i%2==0)) := by
  native_decide
end RingGate25


