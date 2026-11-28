import HistoryRank33
namespace Predict33
open HistoryRank33 (dist)
-- Base exceeds the total number of configurations of three 9-spin hidden layers.
def base := 2^32
def power (e : Nat) := 2^(32*e)
def armDistance (a b : Nat) := ((List.range 4).filter fun i => a.testBit i != b.testBit i).length
def initial (a i : Nat) := (power (dist a i 0),power (dist a i 1))
def advance (a i : Nat) (p : Nat × Nat) :=
  ((p.1+base*p.2)*power (dist a i 0),(base*p.1+p.2)*power (dist a i 1))
def historyWeight (a b c : Nat) :=
  power (armDistance a b+armDistance b c) * (List.range 5).foldl (fun acc i =>
    let v := advance c i (advance b i (initial a i))
    acc*(v.1+v.2)) 1
def histories (c : Nat) := (List.range 16).foldl (fun acc a =>
  (List.range 16).foldl (fun s b => s+historyWeight a b c) acc) 0
-- Independent physical 512-state model with its twelve nearest-neighbor edges.
def edges : List (Nat × Nat) :=
  [(0,1),(1,2),(3,4),(4,5),(6,7),(7,8),(0,3),(3,6),(1,4),(4,7),(2,5),(5,8)]
def inside (s : Nat) := power (edges.filter (fun e => s.testBit e.1 != s.testBit e.2)).length
def ns := List.range 512
def attach (a : Array Nat) (i : Nat) := (ns.map fun s =>
  a[s]!+base*a[s ^^^ 2^i]!).toArray
def next (w : Array Nat) :=
  let v := (List.range 9).foldl attach w
  (ns.map fun s => v[s]!*inside s).toArray
def arms (s : Nat) :=
  ([1,5,7,3].enum.map (fun e => if s.testBit e.2 then 2^e.1 else 0)).sum
def audited := Id.run do
  let w := next (next ((ns.map inside).toArray))
  for c in List.range 16 do
    let raw := ns.foldl (fun z s => if arms s=c then z+w[s]! else z) 0
    if raw != histories c then return false
  return true
theorem exact_three_layers_encoded : audited=true := by native_decide
end Predict33
