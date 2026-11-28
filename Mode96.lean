import Mathlib.Tactic.Ring

namespace Mode96

def sign {R : Type*} [Ring R] (b : Bool) : R := if b then 1 else -1

-- We multiply each single-output-spin Boltzmann weight by a=e^(2K).
-- (a²,a·b,b²) homogenize (a²,a,1), choosing b=1 physically.
def weight {R : Type*} [CommRing R] (a b : R) (x z y : Bool) : R :=
  if x == z then (if x == y then a^2 else b^2) else a*b

-- The numerator of the normalized one-site Walsh character is exactly
-- proportional to x+z. The identity retains its singular specializations.
theorem walsh_local {R : Type*} [CommRing R] (a b : R) (x z : Bool) :
    2*(a^2+b^2)*(weight a b x z true-weight a b x z false)
      = (a^2-b^2)*(sign x+sign z)*(weight a b x z true+weight a b x z false) := by
  cases x <;> cases z <;> simp [sign,weight] <;> ring

-- If the adjoint equals translation times the operator, translation symmetry
-- entails normality. The application uses the row-weighted inner product.
theorem translated_adjoint {A : Type*} [Semigroup A] (t adj shift : A)
    (h : adj=shift*t) (s : t*shift=shift*t) : t*adj=adj*t := by
  rw [h, ← mul_assoc, s]

-- Exact rational elimination on the direct physical matrix at e^(2K)=2.
-- Each local edge-pair factor is scaled by 2 to avoid fractions on input.
def physical (n x y : Nat) : ℚ :=
  ((List.range n).map fun i => weight (2 : ℚ) 1
    (x.testBit i) (x.testBit ((i+1)%n)) (y.testBit i)).foldl (·*·) 1

def elim : Nat → List (List ℚ) → Nat
  | 0, _ => 0
  | n+1, rows =>
    match rows.find? (fun row => row.head! != 0) with
    | none => elim n (rows.map List.tail!)
    | some p => 1 + elim n ((rows.erase p).map fun r =>
        List.zipWith (fun u v => u - r.head! / p.head! * v) r.tail! p.tail!)

def directRank (n : Nat) : Nat :=
  let states := List.range (2^n)
  elim (2^n) (states.map fun x => states.map (physical n x))

theorem direct_ranks :
    [2,3,4,5].map directRank = [3,6,12,24] := by native_decide

end Mode96
