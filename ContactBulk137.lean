import Mathlib.Tactic.Ring
namespace ContactBulk137

/-- The identical disjoint matchings and the two orientations of each square
    remain after squaring the leading four-source coefficient. -/
theorem remove_disjoint (edges adjacent cycles : ℚ) :
    edges*(edges-1)/2-adjacent+2*cycles-edges^2/2 =
    -edges/2-adjacent+2*cycles := by ring

/-- The factors count interior, boundary-noncorner and corner vertices on
    an open rectangle with each side at least two. -/
theorem square_rectangle (x y : ℚ) :
    -(2*x*y-x-y)/2 -
      (6*(x-2)*(y-2)+3*2*(x+y-4)+4) +2*(x-1)*(y-1) =
    -5*x*y+9*(x+y)/2-2 := by ring

#print axioms remove_disjoint
#print axioms square_rectangle
end ContactBulk137
