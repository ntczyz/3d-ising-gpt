import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace BundledBlocks
variable {R : Type*} [CommSemiring R]
-- Each assignment b fixes all exterior spins. The two internal sums then separate.
theorem pack {B X Y : Type*} [Fintype B] [Fintype X] [Fintype Y]
    (env : B → R) (left : B → X → R) (right : B → Y → R) :
    (∑ b, env b * (∑ x, ∑ y, left b x * right b y)) =
      ∑ b, env b * ((∑ x, left b x) * ∑ y, right b y) := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
-- Any number of separately summed blocks, all evaluated on the same boundary.
theorem packMany {B X : Type*} [Fintype X] (blocks : List (B → X → R)) (b : B) :
    blocks.foldr (fun w acc => ∑ x, w b x * acc) 1 =
    (blocks.map (fun w => ∑ x, w b x)).prod := by
  induction blocks with
  | nil => rfl
  | cons w rest ih => simp [ih, Finset.sum_mul]
-- a,c are opposite edges. b,d reconnect them. At every vertex the two
-- incident occupation bits must coincide. These are all sixteen possibilities.
def sectors : List (Bool × Bool × Bool × Bool) :=
  [false,true].bind fun a => [false,true].bind fun b =>
  [false,true].bind fun c => [false,true].map fun d => (a,b,c,d)
def admitted := sectors.filter fun (a,b,c,d) => a == b && b == c && c == d && d == a
theorem squareSectors : admitted = [(false,false,false,false),(true,true,true,true)] := by decide
def weight (t : R) (s : Bool × Bool × Bool × Bool) : R :=
  let e := fun (used : Bool) => if used then t else 1
  e s.1 * e s.2.1 * e s.2.2.1 * e s.2.2.2
theorem squareClosure (t : R) :
    (admitted.map (weight t)).foldr (·+·) 0 = 1+t^4 := by
  rw [squareSectors]
  simp [weight]
  ring
end BundledBlocks

namespace BundledBlocks
open scoped BigOperators
-- The scalar two-wing approximation is exact precisely when the relevant
-- minors vanish after weighting. This holds for arbitrarily many port masks.
theorem residual {R I J : Type*} [CommRing R] [Fintype I] [Fintype J]
    (h : I → J → R) (i₀ : I) (j₀ : J) (l : I → R) (r : J → R) :
    h i₀ j₀ * (∑ i, ∑ j, l i * r j * h i j) -
      (∑ i, l i * h i j₀) * (∑ j, r j * h i₀ j) =
    ∑ i, ∑ j, l i * r j * (h i₀ j₀ * h i j - h i j₀ * h i₀ j) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring
end BundledBlocks
namespace BundledBlocks
open scoped BigOperators
-- GKS is supplied as a hypothesis on the exterior's spin moments.
-- Multiplication of monomials is symmetric difference of their source sets.
theorem manyWingLower {G : Type*} [Monoid G] {S : Type*} [LinearOrderedCommRing S]
    (m : G → S) (unitMoment : m 1 = 1) (pos : ∀ g, 0 ≤ m g)
    (gks : ∀ a b, m a * m b ≤ m (a*b)) (w : List G) :
    (w.map m).prod ≤ m w.prod := by
  induction w with
  | nil => simp [unitMoment]
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons]
    exact le_trans (mul_le_mul_of_nonneg_left ih (pos a)) (gks a w.prod)
end BundledBlocks
