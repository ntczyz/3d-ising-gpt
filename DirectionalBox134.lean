import Mathlib.Data.List.Sort
import Mathlib.Tactic.Ring

/-! Four-cut squarefree log cumulant. Encode the moment monomials h1,h2,h3,h4
by distinct primes 2,3,5,7 for exact counting of their multiplicities. -/
namespace DirectionalBox134

/-- Product of run weights for a mask of active longitudinal cuts.
Mask bits are read left to right or right to left, with identical runs. -/
def runWeight (s : Nat) : Nat :=
  match s with
  | 0 => 1
  | 1 | 2 | 4 | 8 => 2
  | 3 | 6 | 12 => 3
  | 5 | 9 | 10 => 4
  | 7 | 14 => 5
  | 11 | 13 => 6
  | 15 => 7
  | _ => 0

/-- Ordered decompositions of the requested mask into p nonempty disjoint
subsets describe the squarefree coefficients of the p-th ordinary power. -/
def products : Nat → Nat → List Nat
  | 0,s => if s=0 then [1] else []
  | p+1,s => (List.range (s+1)).bind fun i =>
      if i>0 ∧ i &&& s = i then
        (products p (s ^^^ i)).map fun x => runWeight i * x
      else []

theorem fourcut_histogram :
    products 1 15 = [7] ∧
    List.mergeSort (· ≤ ·) (products 2 15) =
      List.replicate 2 9 ++ List.replicate 4 10 ++ List.replicate 6 12 ++ List.replicate 2 16 ∧
    List.mergeSort (· ≤ ·) (products 3 15) = List.replicate 18 12 ++ List.replicate 18 16 ∧
    products 4 15 = List.replicate 24 16 := by decide

/-- Apply log(1+u) to the histogram, clearing denominators by 12.
The formula holds coefficientwise in truncated polynomial rings. -/
theorem fourcut_log {R : Type*} [CommRing R] (a b c d : R) :
    12*d - 6*(2*b^2 + 4*a*c + 6*a^2*b + 2*a^4)
    + 4*(18*a^2*b + 18*a^4) - 3*(24*a^4)
    = 12*(d-2*a*c-b^2+3*a^2*b-a^4) := by ring

#print axioms fourcut_histogram
#print axioms fourcut_log
end DirectionalBox134
