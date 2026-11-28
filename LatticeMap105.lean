import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Ring

namespace LatticeMap105
open scoped BigOperators

-- Each monomial denotes a vertex; a translated edge is a monomial in
-- its orientation channel. These identities survive reduction modulo 2.
def boundary {R : Type*} [CommRing R] (x y z a b c : R) :=
  (x-1)*a+(y-1)*b+(z-1)*c

theorem face_cycle {R : Type*} [CommRing R] (x y z p : R) :
    boundary x y z ((1-y)*p) ((x-1)*p) 0 = 0 := by
  unfold boundary
  ring

def segment {R : Type*} [CommRing R] (q : R) : Nat → R
  | 0 => 0
  | n+1 => segment q n + q^n

theorem segment_boundary {R : Type*} [CommRing R] (q : R) (n : Nat) :
    (q-1)*segment q n=q^n-1 := by
  induction n with
  | zero => simp [segment]
  | succ n ih => rw [segment,mul_add,ih,pow_succ]; ring

-- Validate the fixed-point counting lemma before using it in the diagrams.
theorem fixed_sum (G X : Type*) [Group G] [Fintype G] [Fintype X] [MulAction G X]
    [∀ g : G, Fintype (MulAction.fixedBy X g)] :
    Fintype.card G ∣ ∑ g : G, Fintype.card (MulAction.fixedBy X g) := by
  classical
  letI : Fintype (Quotient (MulAction.orbitRel G X)) := Fintype.ofFinite _
  exact ⟨_, (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X).trans
    (Nat.mul_comm _ _)⟩

-- Directions are +x,-x,+y,-y,+z,-z. Rotation and a coordinate mirror
-- generate the eight symmetries of the square transverse section.
def rot : Nat → Nat
  | 2 => 4 | 4 => 3 | 3 => 5 | 5 => 2 | i => i
def mirror : Nat → Nat
  | 4 => 5 | 5 => 4 | i => i
def orient (j i : Nat) : Nat :=
  (rot^[j%4]) (if j<4 then i else mirror i)
def dirs := List.range 6
def selected (mask i : Nat) := (mask / 2^i) % 2

-- At every fixed vertex the nonfixed incident edges of a symmetric
-- configuration contribute even parity, for every orientation and star.
theorem star_parity : (List.range 8).all (fun j => (List.range 64).all (fun mask =>
    !(dirs.all (fun i => selected mask i == selected mask (orient j i))) ||
    (((dirs.filter (fun i => orient j i != i)).map (selected mask)).sum % 2 == 0))) = true :=
  by native_decide

theorem fixed_directions :
    (List.range 8).map (fun j => dirs.filter (fun i => orient j i == i)) =
      [[0,1,2,3,4,5],[0,1],[0,1],[0,1],[0,1,2,3],[0,1],[0,1,4,5],[0,1]] := by decide

-- Signed tuples give the coefficients of the normalized graph sum.
theorem congruence (c3 c2 c1 orbits pairs : ℤ)
    (h8 : c3+2*c2+5*c1=8*orbits) (h2 : c2+c1=2*pairs) :
    c3-2*c2+c1=8*(orbits-pairs) := by omega

end LatticeMap105
