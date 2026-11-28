import Collective38
namespace Collective38
-- A 3x3 open layer on sites 0..8 and a second copy on sites 9..17.
def slabEdges : List Nat := (List.range 18).bind fun i =>
  (([1,3,9] : List Nat).filter (fun d =>
    (d == 1 && i%3 < 2) || (d == 3 && (i/3)%3 < 2) || (d == 9 && i < 9))).map
      (fun d => 2^i + 2^(i+d))
def countBoundary : List Nat → Nat → Nat → Nat
  | _, 0, s => if s == 0 then 1 else 0
  | [], _+1, _ => 0
  | e::es, k+1, s => countBoundary es (k+1) s + countBoundary es k (s ^^^ e)
def terminals := 2^1 + 2^3 + 2^4 + 2^5
def pairTerm (a b : Nat) := countBoundary slabEdges 1 a * countBoundary slabEdges 2 b +
    countBoundary slabEdges 2 a * countBoundary slabEdges 1 b
def disconnected3 := ([3,4,5] : List Nat).foldl (fun total i =>
  let a := 2^1 + 2^i
  total + pairTerm a (terminals ^^^ a)) 0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem actual_slab_counts :
  countBoundary slabEdges 2 terminals = 0 ∧
  countBoundary slabEdges 3 terminals = 3 ∧ disconnected3 = 5 := by decide
end Collective38
