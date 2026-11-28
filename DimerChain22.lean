import Mathlib.Tactic.Ring
namespace DimerChain22
-- n is the number of degree-four contacts, hence the number of squares is n+1.
-- Joining a fresh square either maintains its circuit or splices it into
-- the unique old circuit through the two previously terminal half-edges.
def circuitSum {A : Type*} [CommSemiring A] (w : A) : Nat → A
  | 0 => w
  | n+1 => circuitSum w n*w + circuitSum w n + circuitSum w n
theorem closed {A : Type*} [CommSemiring A] (w : A) (n : Nat) :
    circuitSum w n=w*(w+2)^n := by
  induction n with
  | zero => simp [circuitSum]
  | succ n ih => simp only [circuitSum, ih, pow_succ]; ring
end DimerChain22
