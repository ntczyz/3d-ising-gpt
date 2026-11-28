import Mathlib.Data.List.Permutation
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Int
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace MixedPaths101

abbrev Site := ℤ × ℤ × ℤ

def axial : Site := (1,0,0)

def steps : List Site := [axial,(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]

def simplePath (p : List Site) : Bool :=
  decide ((p.scanl (· + ·) (0 : Site)).Nodup)

def byPosition (j : Nat) : Nat :=
  (steps.permutations.filter (fun p => simplePath p && (p[j]? == some axial))).length

theorem mixed_count : (steps.permutations.filter simplePath).length = 32 := by decide

theorem positions : ([0,1,2,3,4].map byPosition) = [0,8,16,8,0] := by decide

end MixedPaths101
