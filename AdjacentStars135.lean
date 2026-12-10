import Mathlib.Data.Int.Lemmas
import Mathlib.Algebra.BigOperators.Group.List

namespace AdjacentStars135

abbrev Site := ℤ × ℤ × ℤ
def next (v : Site) : List Site :=
  let (x,y,z) := v
  [(x+1,y,z),(x-1,y,z),(x,y+1,z),(x,y-1,z),(x,y,z+1),(x,y,z-1)]

/-- Distinct incident edges at the two saturated centers are already occupied.
    A residual walk therefore avoids both centers. -/
def walks : ℕ → Site → Site → ℕ
  | 0, a, b => if a = b then 1 else 0
  | n+1, a, b => ((((next a).filter (fun v => v != (0,0,0) && v != (0,0,1))).map
      (fun v => walks n v b))).sum

def bottom : Site := (0,0,-1)
def top : Site := (0,0,2)
def sides : List Site := [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)]
def up (v : Site) : Site := (v.1,v.2.1,v.2.2+1)

/-- Actual cubic-grid path counts for the exceptional pair of end sites,
and for every possible length-two partner of each end. -/
theorem ends :
    ([1,2,3].map (fun n => walks n bottom top) = [0,0,0]) ∧
    (sides.map (walks 1 bottom) = [0,0,0,0]) ∧
    (sides.map (fun v => walks 1 top (up v)) = [0,0,0,0]) ∧
    (sides.map (walks 2 bottom) = [1,1,1,1]) ∧
    (sides.map (fun v => walks 2 top (up v)) = [1,1,1,1]) ∧
    (sides.map (fun v => walks 2 bottom (up v)) = [0,0,0,0]) ∧
    (sides.map (walks 2 top) = [0,0,0,0]) := by decide

theorem vertical_pairs :
    (sides.map fun p => sides.map fun q => walks 1 p (up q)) =
      [[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]] ∧
    (sides.all fun p => sides.all fun q =>
      walks 1 p q == 0 && walks 1 (up p) (up q) == 0) = true := by decide

theorem minimal_counts :
    sides.length = 4 ∧ 11+2+2+3 = 18 ∧ 16^2*(3*sides.length) = 3072 := by decide

#print axioms ends
#print axioms vertical_pairs
#print axioms minimal_counts
end AdjacentStars135
