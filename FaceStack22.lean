import Mathlib.Tactic.Ring
namespace FaceStack22
def groups : List (List Nat) := [[0,15],[1,2,4,8,7,11,13,14],[3,6,12,9],[5,10]]
def exponent (s v : Nat) := ((List.range 4).filter fun i => s.testBit i==v.testBit i).length +
    ((List.range 4).filter fun i => v.testBit i==v.testBit ((i+1)%4)).length
def counts (s : Nat) (g : List Nat) :=
  (List.range 9).map fun k => (g.filter fun v => exponent s v == k).length
theorem symbolicRows : groups.all (fun g => g.all fun s =>
    groups.all fun h => counts s h == counts g.head! h) = true := by decide
theorem cover : (List.range 16).all (fun s => (groups.filter (·.contains s)).length==1) = true := by decide
end FaceStack22
