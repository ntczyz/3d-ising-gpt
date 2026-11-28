import Lean

namespace Ising

/-! For a chosen edge subset, the power of the spin at each vertex
    equals its degree in that subset. Sum the resulting monomial over
    all spin choices. The accumulator is its sign so far. -/
def spinSum : List Nat → Int → Int
  | [], a => a
  | d :: ds, a =>
    spinSum ds a + spinSum ds (if d % 2 == 0 then a else -a)

theorem even_degree_filter (ds : List Nat) (a : Int) :
    spinSum ds a =
      if ds.all (fun d => d % 2 == 0) then a * 2^ds.length else 0 := by
  induction ds generalizing a with
  | nil => simp [spinSum]
  | cons d ds ih =>
    cases hd : (d % 2 == 0) <;>
      cases hs : ds.all (fun k => k % 2 == 0) <;>
      simp [spinSum, ih, hd, hs, Int.pow_succ, ← Int.mul_assoc,
            Int.neg_mul] <;> omega

/-! Free-boundary 2 × 2 × 2 cube. Vertex x + 2*y + 4*z has spin bit
    number x + 2*y + 4*z of the configuration. An edge is counted only
    from its endpoint with coordinate zero along that axis. -/
def bit (n i : Nat) : Nat := n / 2^i % 2

def broken (s : Nat) : Nat := Id.run do
  let mut k := 0
  for v in List.range 8 do
    for axis in List.range 3 do
      if bit v axis == 0 && bit s v != bit s (v + 2^axis) then
        k := k + 1
  return k

def spectrum := (List.range 256).map broken

def degeneracies := (List.range 13).map fun k =>
  (spectrum.filter (· == k)).length

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem cube_spectrum : degeneracies =
    [2,0,0,16,30,48,64,48,30,16,0,0,2] := by decide

theorem cube_bound : spectrum.all (· ≤ 12) = true := by decide

/-! Self-avoiding polygons of the infinite simple cubic lattice.
    Choose the origin as root and count both traversal directions.
    During the first n-1 steps every visited vertex is new. The last
    step must lead back to the origin. -/
abbrev Site := Int × Int × Int
def origin : Site := (0,0,0)
def neighbors : Site → List Site
  | (x,y,z) => [(x+1,y,z),(x-1,y,z),(x,y+1,z),(x,y-1,z),
                (x,y,z+1),(x,y,z-1)]

def returning : Nat → Site → List Site → Nat
  | 0, p, _ => if (neighbors p).contains origin then 1 else 0
  | n+1, p, seen =>
    ((neighbors p).map fun q =>
      if seen.contains q then 0 else returning n q (q :: seen)).foldl (· + ·) 0

theorem rooted_squares : returning 3 origin [origin] = 24 := by decide
theorem rooted_hexagons : returning 5 origin [origin] = 264 := by decide

-- Per-site polygon counts, with n roots and two directions per polygon.
theorem square_density : returning 3 origin [origin] / (2*4) = 3 := by decide
theorem hexagon_density : returning 5 origin [origin] / (2*6) = 22 := by decide

-- Condition on the normalized fourth-order coefficient. Compare Eq. (44)
-- of D. Zhang, Symmetry 13 (2021), 1837, which gives -3 instead.
theorem quartic_obstruction (c : Int)
    (h : c = Int.ofNat (returning 3 origin [origin] / (2*4))) :
    c ≠ -3 := by
  rw [h, square_density]
  decide

#print axioms cube_spectrum
#print axioms even_degree_filter
#print axioms cube_bound
#print axioms rooted_squares
#print axioms rooted_hexagons
#print axioms square_density
#print axioms hexagon_density
#print axioms quartic_obstruction

end Ising
