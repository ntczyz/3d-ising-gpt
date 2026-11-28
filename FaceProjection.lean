import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

namespace FaceProjection
open scoped BigOperators

-- One Boolean auxiliary sign per face. Each of two ribbon families may
-- occupy the face once. The true value of the auxiliary bit denotes -1.
def faceFactor (a left right : Bool) : ℤ :=
  if left = right then 1 else if a then -1 else 1

theorem one_face (u v : Bool) :
    (∑ a : Bool, faceFactor a u v) = if u = v then 2 else 0 := by
  cases u <;> cases v <;> decide

-- Sum over all 2^#F auxiliary fields, with no geometric assumptions.
theorem projector {F : Type*} [Fintype F] [DecidableEq F] (u v : F → Bool) :
    (∑ a : F → Bool, ∏ p : F, faceFactor (a p) (u p) (v p)) =
    if u = v then (2 : ℤ) ^ Fintype.card F else 0 := by
  classical
  have h := Finset.prod_univ_sum (fun _ : F => (Finset.univ : Finset Bool))
    (fun p a => faceFactor a (u p) (v p))
  simp only [Fintype.piFinset_univ] at h
  rw [← h]
  simp_rw [one_face]
  split_ifs with eq
  · subst v
    simp
  · obtain ⟨p,hp⟩ : ∃ p, u p ≠ v p := by
      by_contra no
      exact eq (funext (fun p => by by_contra hp; exact no ⟨p,hp⟩))
    exact Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hp)

-- Boxes with nonzero side lengths. x i selects the ribbon around slice
-- x=i, similarly y and z. On each of the two opposite xy faces, each
-- elementary plaquette indexed (i,j) receives x i and y j; and cyclically.
def shellMatch {I J L : Type*} (x : I → Bool) (y : J → Bool) (z : L → Bool) :=
  (∀ i j, x i = y j) ∧ (∀ j k, y j = z k) ∧ (∀ k i, z k = x i)

theorem shell_rigidity {I J L : Type*} [Nonempty I] [Nonempty J] [Nonempty L]
    (x : I → Bool) (y : J → Bool) (z : L → Bool) :
    shellMatch x y z ↔
      ∃ b : Bool, (∀ i, x i = b) ∧ (∀ j, y j = b) ∧ (∀ k, z k = b) := by
  constructor
  · obtain ⟨i₀⟩ := ‹Nonempty I›
    obtain ⟨j₀⟩ := ‹Nonempty J›
    rintro ⟨hxy,_,hzx⟩
    exact ⟨x i₀, fun i => (hxy i j₀).trans (hxy i₀ j₀).symm,
      fun j => (hxy i₀ j).symm, fun k => hzx k i₀⟩
  · rintro ⟨b,hx,hy,hz⟩
    exact ⟨fun i j => (hx i).trans (hy j).symm,
      fun j k => (hy j).trans (hz k).symm, fun k i => (hz k).trans (hx i).symm⟩

-- Symbolic average of the three elementary cube ribbons. Pair opposite
-- faces and multiply their auxiliary signs to get a,b,c. Each pair product
-- has the uniform ± law, independently. The ribbon characters are ab,bc,ca.
def sign (x : Bool) : ℤ := if x then -1 else 1

theorem cube_ribbons (x y z : ℤ) :
    (∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
      (1 + x * sign a * sign b) * (1 + y * sign b * sign c) *
      (1 + z * sign c * sign a)) = 8 * (1 + x*y*z) := by
  simp only [Fintype.sum_bool, sign, Bool.false_eq_true, if_false, if_true]
  ring

-- Total exponent with every slice ribbon switched on: sum of slice
-- perimeters, twice the boundary area 2(ab + bc + ca).
theorem box_exponent (a b c : ℕ) :
    a*(2*(b+c))+b*(2*(a+c))+c*(2*(a+b)) = 4*(a*b+b*c+c*a) := by ring

-- A bridge to a physical two-colour partition of Ising bonds. A red/blue
-- choice never changes this exact compatibility law for disagreements.
def disagree (x y : Bool) : Bool := xor x y

theorem physical_face (a b c d : Bool) :
    xor (xor (disagree a b) (disagree b c))
        (xor (disagree c d) (disagree d a)) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

-- A simple torus obstruction. A uniform disagreement on all positive
-- x-bonds and no y,z bonds meets each square evenly, yet at width three
-- a single horizontal x-cycle already contradicts single-valued spins.
theorem odd_three_torus_obstruction (a b c : Bool) :
    ¬ (disagree a b = true ∧ disagree b c = true ∧ disagree c a = true) := by
  cases a <;> cases b <;> cases c <;> decide

-- Weighted face profiles can be accumulated independently on the two
-- colours, then glued. No independent-face assumption enters this identity.
theorem profile_contraction {S R B A : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype B] [CommSemiring A]
    (r : R → S) (b : B → S) (u : R → A) (v : B → A) :
    (∑ s, (∑ x, if r x = s then u x else 0) *
      (∑ y, if b y = s then v y else 0)) =
    ∑ x, ∑ y, if b y = r x then u x * v y else 0 := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp_rw [ite_mul, zero_mul]
  simp [mul_ite]

#print axioms projector
#print axioms shell_rigidity
#print axioms cube_ribbons
#print axioms box_exponent
#print axioms physical_face
#print axioms odd_three_torus_obstruction
#print axioms profile_contraction
end FaceProjection
