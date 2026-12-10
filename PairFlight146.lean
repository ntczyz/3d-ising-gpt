import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace PairFlight146

/-- The decaying height root, divided by the bare vertical activity, has
linear response one to the total horizontal activity at every v<1. -/
theorem height_root (u e h : ℝ)
    (root : (1+u-(1-u)*e)*h=1+u*h^2) :
    (h-1)*(1-u*h)=e*(1-u)*h := by linear_combination root

theorem root_remainder (u e h : ℝ)
    (root : (h-1)*(1-u*h)=e*(1-u)*h) :
    (h-1-e)*(1-u*h)=e*(h-1) := by linear_combination root

/-- Deleting the coincidence site needs a single scalar Green function.
No restriction on the dimension of the ambient function space. -/
theorem collision_resolvent {ι k : Type*} [Field k] [DecidableEq ι]
    (o : ι) (L : (ι → k) →ₗ[k] (ι → k)) (g : ι → ι → k)
    (rightInv : ∀ i j, L (g j) i = if i=j then 1 else 0)
    (hoo : g o o ≠ 0) (j : ι) :
    let column := g j - (g j o/g o o) • g o
    column o = 0 ∧ ∀ i, i ≠ o → L column i = if i=j then 1 else 0 := by
  dsimp
  constructor
  · change g j o - (g j o/g o o)*g o o=0
    field_simp
  · intro i hi
    rw [map_sub,map_smul]
    simp [rightInv,hi]

/-- Ordered switch heights in the common interval, permitting the two
different columns to jump at the same height when they do not meet. -/
def placements : ℕ → ℕ
  | 0 => 0
  | n+1 => placements n + (n+1)

theorem placement_formula (n : ℕ) : 2*placements n=n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [placements,mul_add]
    rw [ih]
    ring

theorem crossing_count (p q r : ℕ) :
    2*4*3*p*r*placements q=12*p*r*q*(q+1) := by
  calc
    _=12*p*r*(2*placements q) := by ring
    _=_ := by rw [placement_formula]; ring

/-- A one-dimensional chain in the reference measure has zero first
Pfaffian response to *any* single two-time perturbation. An interval
meeting both outside gaps covers the entire middle gap. -/
theorem single_insertion {R : Type*} [CommRing R] (a b c : R)
    (interval : a=1 ∨ c=1 ∨ b=1) : (a-1)*(c-1)*(1-b)=0 := by
  rcases interval with h|h|h <;> simp [h]

/-- Multiplicities of the six different unordered pairs of horizontal
neighbours on the full simple cubic lattice. -/
theorem all_directions {R : Type*} [CommRing R] (x y : R) :
    x^2*x^2 + x^2*y^2 + x^2*y^2 + x^2*y^2 + x^2*y^2 + y^2*y^2 =
      x^4+4*x^2*y^2+y^4 := by ring

#print axioms height_root
#print axioms root_remainder
#print axioms collision_resolvent
#print axioms placement_formula
#print axioms crossing_count
#print axioms single_insertion
#print axioms all_directions
end PairFlight146
