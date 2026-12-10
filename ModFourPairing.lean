import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! Algebraic steps in the mod-four lift of the signed half-edge Pfaffian.
The graph-to-Pfaffian coefficient identification is a separate combinatorial
argument in ModFourPairing.md. -/

namespace ModFourPairing

/-- The alternating sum of an odd number of copies of one is one.
This is the row expansion factor of a local all-ones Pfaffian. -/
def alternatingOnes : Nat → Int
  | 0 => 0
  | n+1 => 1 - alternatingOnes n

theorem alternating_odd (n : Nat) : alternatingOnes (2*n+1) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega]
    change 1 - (1 - alternatingOnes (2*n+1)) = 1
    rw [ih]
    decide

/-- Signed Pfaffian coefficient times the first correction equals the
unsigned Ising coefficient, for any number of selected inversions. -/
theorem recover_coefficient (n : Nat) :
    (-1 : ZMod 4)^n * (1 + 2*(n : ZMod 4)) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    calc
      _ = (-1 : ZMod 4)^n * (1 + 2*(n : ZMod 4)) -
          4*((-1 : ZMod 4)^n * (1 + (n : ZMod 4))) := by ring
      _ = 1 := by rw [show (4 : ZMod 4) = 0 by decide, zero_mul, sub_zero, ih]

/-- Signed and corrected sums at arbitrary weights in Z/4.
The list contains (inversion count, monomial weight) for each even support. -/
theorem recover_sum (terms : List (Nat × ZMod 4)) :
    (terms.map (fun t => (-1 : ZMod 4)^t.1 * (1 + 2*(t.1 : ZMod 4)) * t.2)).sum
      = (terms.map Prod.snd).sum := by
  induction terms with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, recover_coefficient, one_mul, ih]

#print axioms alternating_odd
#print axioms recover_coefficient
#print axioms recover_sum

/-- Lexicographic directed edges of the open square: 01, 02, 13, 23.
Half-edge h is attached to vertex squareVertex h. -/
def squareVertex (h : Nat) : Nat := [0,1,0,2,1,3,2,3].get! h

/-- Above-diagonal skew entry, as the exponent of the uniform weight. -/
def squareEntry (h j : Nat) : Option Nat :=
  if h/2 = j/2 then some 0
  else if squareVertex h = squareVertex j then
    some ((if h%2 = 0 then 1 else 0) + (if j%2 = 0 then 1 else 0))
  else none

/-- Signed monomials in the Pfaffian row expansion; true denotes negative. -/
def squareTerms : Nat → List Nat → List (Bool × Nat)
  | _, [] => [(false,0)]
  | 0, _ :: _ => []
  | fuel+1, h :: rest => rest.enum.bind fun (k,j) =>
      match squareEntry h j with
      | none => []
      | some deg => (squareTerms fuel (rest.erase j)).map fun (neg, n) =>
          (xor neg (k%2 == 1), n + deg)

theorem square_pfaffian_terms :
    squareTerms 4 (List.range 8) = [(false,0), (true,4)] := by decide

#print axioms square_pfaffian_terms

end ModFourPairing
