import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.CharP.Basic
open scoped BigOperators

namespace Switch98

variable {E V : Type*}

-- An edge is selected in each colour independently. Flipping a selected
-- edge toggles both colours; outside the selected set both values stay put.
def flip (s a : E → Bool) : E → Bool := fun e => xor (s e) (a e)

theorem twice (s a : E → Bool) : flip s (flip s a) = a := by
  funext e
  simp only [flip]
  cases s e <;> cases a e <;> rfl

theorem outside (s a : E → Bool) (e : E) (h : s e = false) :
    flip s a e = a e := by
  simp only [flip,h]
  cases a e <;> rfl

def count (b : Bool) : Nat := if b then 1 else 0

theorem edge_degree (s a b : E → Bool) (e : E)
    (h : s e = true → a e ≠ b e) :
    count (flip s a e) + count (flip s b e) = count (a e) + count (b e) := by
  cases hs : s e <;> cases ha : a e <;> cases hb : b e <;>
    simp_all [flip,count]

theorem disagreement (s a b : E → Bool) (e : E) :
    xor (flip s a e) (flip s b e) = xor (a e) (b e) := by
  simp only [flip]
  cases s e <;> cases a e <;> cases b e <;> rfl

-- For a Gibbs factor u_e raised to the two-colour edge count, the
-- switching equality holds even for arbitrary edge-dependent weights.
theorem preserves_weight {R : Type*} [CommMonoid R] (edges : Finset E)
    (u : E → R) (s a b : E → Bool) (h : ∀ e ∈ edges, s e = true → a e ≠ b e) :
    (∏ e ∈ edges, (u e) ^ (count (flip s a e) + count (flip s b e))) =
    ∏ e ∈ edges, (u e) ^ (count (a e) + count (b e)) := by
  apply Finset.prod_congr rfl
  intro e he
  rw [edge_degree s a b e (h e he)]

def parity (a : E → Bool) : List E → Bool
  | [] => false
  | e :: es => xor (a e) (parity a es)

theorem parity_flip (s a : E → Bool) (edges : List E) :
    parity (flip s a) edges = xor (parity s edges) (parity a edges) := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    simp only [parity,flip,ih]
    cases s e <;> cases a e <;> cases parity s es <;> cases parity a es <;> rfl

-- incidence v lists each incident edge, with both ends counted for loops.
def source (incidence : V → List E) (a : E → Bool) (v : V) : Bool :=
  parity a (incidence v)

theorem sources (incidence : V → List E) (a s : E → Bool) (v : V) :
    source incidence (flip s a) v =
      xor (source incidence s v) (source incidence a v) :=
  parity_flip s a (incidence v)

theorem path_endpoints (incidence : V → List E) (a s : E → Bool)
    (endpoints : V → Bool) (h : ∀ v, source incidence s v = endpoints v) (v : V) :
    source incidence (flip s a) v =
      (if endpoints v then !(source incidence a v) else source incidence a v) := by
  rw [sources,h]
  cases endpoints v <;> cases source incidence a v <;> rfl

end Switch98

namespace Reflection98

-- Each entry stands for one selected/unselected two-cycle of incident
-- edges at a fixed vertex. Both members have the same occupancy.
def pairedIncidences : List Bool → List Bool
  | [] => []
  | b::bs => b::b::pairedIncidences bs

theorem paired_even (bits : List Bool) (fixedBits : List Bool) :
    Switch98.parity id (pairedIncidences bits ++ fixedBits) =
      Switch98.parity id fixedBits := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    change xor b (xor b (Switch98.parity id (pairedIncidences bs ++ fixedBits))) = _
    rw [ih]
    cases b <;> cases Switch98.parity id fixedBits <;> rfl

-- The odd source may be supported on the fixed set. A paired orbit also
-- contributes zero to a coefficient over any characteristic-two ring.
theorem paired_sum {R : Type*} [CommRing R] [CharP R 2] (a : R) :
    a+a = 0 := by
  rw [← two_mul,show (2:R)=0 from CharP.cast_eq_zero R 2,zero_mul]

-- Multiplication is Cauchy convolution when the factors are series.
-- This cross-product version uses neither a field nor division.
theorem cross_product {R : Type*} [CommMonoid R] (n d h : R) :
    (n*h)*d = n*(d*h) := by ac_rfl

theorem common_factor {F : Type*} [Field F] (n d h : F) (hh : h ≠ 0) :
    (n*h)/(d*h) = n/d := mul_div_mul_right n d hh

-- If the line has a unique source subgraph u^d and empty even
-- denominator, any equal common factors cancel under both reflections.
theorem two_reflections {F : Type*} [Field F] (u a b : F) (d : Nat)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ((u^d*a)*b)/((1*a)*b) = u^d := by
  rw [common_factor _ _ _ hb, common_factor _ _ _ ha, div_one]

end Reflection98
