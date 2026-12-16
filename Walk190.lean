import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The first two boundary coefficients. a j counts avoidance in 2j+1 steps,
f j a first hit in 2j+1 steps. k counts additional collision-free pairs
of steps to the left of the correction. No uniform root is assumed. -/
namespace Walk190
open Finset
open scoped BigOperators
noncomputable section

variable {R : Type*} [CommRing R]
def overlap (a f : ℕ → R) (n k : ℕ) :=
    ∑ i ∈ range n, a (i+1)*f (n+k-i)

theorem push (a f : ℕ → R) (n k : ℕ) :
    overlap a f (n+1) k = overlap a f n (k+1)+a (n+1)*f (k+1) := by
  unfold overlap
  rw [sum_range_succ,show n+1+k=n+(k+1) by omega,show n+(k+1)-n=k+1 by omega]

def body (D C : R) (a f : ℕ → R) (n k : ℕ) :=
    -f (n+2+k) - 2*((n:R)+1)*(D-1)*a (n+1+k)
      - 4*D*C*a (n+k)-2*(D-2)*overlap a f n k

structure Rule (D C : R) (a f : ℕ → R) (b : ℕ → ℕ → R) : Prop where
  initial : ∀ k, b 0 k = -f (k+1)
  last : ∀ k, b 1 k = b 0 (k+1) - 2*(D-1)*a (k+1) - 4*D*C*a k
  next : ∀ n k, b (n+2) k = b (n+1) (k+1) - 2*(D-1)*a (n+2+k)
      -2*(D-2)*a (n+1)*f (k+1)

theorem telescope {D C : R} {a f : ℕ → R} {b : ℕ → ℕ → R}
    (h : Rule D C a f b) (n k : ℕ) : b (n+1) k=body D C a f n k := by
  induction n generalizing k with
  | zero =>
    rw [h.last,h.initial,body,overlap,sum_range_zero,Nat.cast_zero,Nat.zero_add,
        Nat.zero_add,Nat.zero_add,show 2+k=k+1+1 by omega,show 1+k=k+1 by omega]
    ring
  | succ n ih =>
    rw [h.next,ih,body,body,push,Nat.cast_succ]
    rw [show n+1+2+k=n+2+(k+1) by omega,
        show n+1+1+k=n+2+k by omega,
        show n+1+(k+1)=n+2+k by omega,
        show n+(k+1)=n+1+k by omega]
    ring

def correction (D C : R) (a f : ℕ → R) (n : ℕ) :=
    -f (n+2) - (2*((n:R)+2)*(D-1)-1)*a (n+1)
       -4*D*C*a n-2*(D-2)*overlap a f n 0

theorem project {D C : R} {a f : ℕ → R} {b : ℕ → ℕ → R}
    (h : Rule D C a f b) (n : ℕ) :
    b (n+1) 0 - (D-1)*a (n+1) - (D-2)*a (n+1) =
       correction D C a f n := by
  rw [telescope h,body,correction]
  simp only [Nat.add_zero]
  ring

/-- An ordered sum counts each pair in both orders. Every neighbour
pair avoids D-2 distinguished neighbours. -/
theorem omit {D A T : ℚ} (nz : D≠0) (counts : 2*D*T=(D-2)*D*A) :
    2*T=(D-2)*A := by
  apply mul_left_cancel₀ nz
  linarith only [counts]

theorem first (D : R) :
    D^2*(D-1)-(2*D-3) = (D-2)^3+5*(D-2)^2+6*(D-2)+3 := by
  ring

#print axioms push
#print axioms telescope
#print axioms project
#print axioms omit
#print axioms first
end
end Walk190
