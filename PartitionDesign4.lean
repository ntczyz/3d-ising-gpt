import Mathlib.Data.List.Basic

namespace PartitionDesign4
-- 0,1; 2,3; 4,5 are opposite axis directions. An incident elementary
-- square is uniquely identified by its two outgoing directions.
def squares : List (Nat × Nat) := (List.range 6).bind fun a =>
  ((List.range 6).filter fun b => decide (a<b ∧ a/2≠b/2)).map fun b => (a,b)
def pairs := squares.bind fun p =>
  (squares.filter (fun q => decide (6*p.1+p.2<6*q.1+q.2))).map fun q => (p,q)
def shareEdge (p q : Nat × Nat) : Bool :=
  p.1==q.1 || p.1==q.2 || p.2==q.1 || p.2==q.2
theorem figure_eights :
    squares.length=12 ∧ pairs.length=66 ∧
    (pairs.filter (fun (p,q) => shareEdge p q)).length=36 ∧
    (pairs.filter (fun (p,q) => !(shareEdge p q))).length=30 := by decide
end PartitionDesign4
