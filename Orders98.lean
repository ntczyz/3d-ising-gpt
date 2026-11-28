import Sparse57
namespace Orders98
open Sparse57 (Point dirs shift)

def zero : Point := (0,0,0)
-- The final step must close the polygon. Interior vertices cannot repeat.
def closed (moves : List Point) : Nat → Point → List Point → Nat
  | 0, a, _ => ((moves.map (shift a)).filter (· == zero)).length
  | n+1, a, seen => (moves.map fun step =>
      let b := shift a step
      if seen.contains b then 0 else closed moves n b (b::seen)).sum

def rooted (dim length : Nat) := closed (dirs.take (2*dim)) (length-1) zero [zero]

theorem polygons :
    [4,6,8].map (rooted 2) = [8*1,12*2,16*7] ∧
    [4,6,8].map (rooted 3) = [8*3,12*22,16*207] := by native_decide

-- Twice the per-site log coefficient at order eight. Distinct
-- plaquettes that share a bond and repeated plaquettes are subtracted.
def twiceLogEight (dim p4 p8 : Int) :=
  let around := 2*(dim-1)
  2*p8 - p4 - dim*around*(around-1)

theorem seventh :
    4*twiceLogEight 2 1 7-6*2 = 2*12 ∧
    4*twiceLogEight 3 3 207-6*22 = 3*456 ∧
    (456-2*12 : Int)%32=16 := by decide
end Orders98
