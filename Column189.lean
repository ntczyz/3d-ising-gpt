import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Two contacts at each transverse cut. The chain is exact in s.
The single-height convolution is encoded after clearing 1-s^2. -/
namespace Column189
open Finset
open scoped BigOperators
variable {R : Type*} [CommRing R]

def chain (s : R) (m : ℕ) := s^m
def K (s c : R) (m : ℕ) := ((m:R)+c)*s^m
def tail (s : R) (d L : ℕ) :=
    ∑ i ∈ range L, s^(d+2+2*i)

theorem tail_sum (s : R) (d L : ℕ) :
    (1-s^2)*tail s d L=s^(d+2)-s^(d+2+2*L) := by
  induction L with
  | zero => simp [tail]
  | succ L ih =>
    rw [tail,sum_range_succ,mul_add,← tail,ih,
        show d+2+2*(L+1)=d+2+2*L+2 by omega,pow_add _ _ 2]
    ring

theorem full (s c : R) (hc : (1-s^2)*c=1+s^2) (d L : ℕ) :
    (1-s^2)*(((d:R)+1)*s^d+2*tail s d L-K s c d) =
      -2*s^(d+2+2*L) := by
  rw [mul_sub,mul_add,mul_left_comm _ (2:R),tail_sum,K,
      show s^(d+2)=s^d*s^2 by rw [pow_add]]
  linear_combination -(s^d)*hc

/-- Intervals of lengths m=a+1 and m+d. There are d+1
placements of the shorter interval fully inside the longer and two
placements for each strictly intermediate positive overlap. -/
def connected (s : R) (a d : ℕ) :=
    ((d:R)+1)*s^d + 2*(∑ j ∈ range a, s^(d+2+2*j))
    - ((d:R)+2*a+1)*s^(d+2+2*a)

theorem reflection (s c : R) (hc : (1-s^2)*c=1+s^2) (a d : ℕ) :
    (1-s^2)*(connected s a d-(K s c d-K s c (d+2+2*a)))=0 := by
  have q := full s c hc d a
  unfold tail at q
  unfold connected
  unfold K at q ⊢
  push_cast
  linear_combination q + s^(d+2+2*a)*hc

theorem covariance (s c : R) [IsDomain R] (hn : 1-s^2≠0)
    (hc : (1-s^2)*c=1+s^2) (a d : ℕ) :
    connected s a d=K s c d-K s c (d+2+2*a) := by
  exact sub_eq_zero.mp ((mul_eq_zero.mp (reflection s c hc a d)).resolve_left hn)

def distance (m j : ℕ) := (m-j)+(j-m)
def same (s c : R) (m j : ℕ) := K s c (distance m j) - K s c (m+j)
def different (s c : R) (m j : ℕ) :=
  K s c (distance m j) + if j=0 then 0 else K s c (m+j)
def weight (j : ℕ) : R := if j=0 then 1 else 2

theorem at_origin (s c : R) (j : ℕ) : same s c 0 j=0 := by
  simp [same,distance]

theorem connected_kernel (s c : R) [IsDomain R] (hn : 1-s^2≠0)
    (hc : (1-s^2)*c=1+s^2) (a d : ℕ) :
    same s c (a+1) (a+1+d) = connected s a d := by
  rw [covariance s c hn hc,same,
      show distance (a+1) (a+1+d) = d by unfold distance; omega,
      show (a+1)+(a+1+d)=d+2+2*a by omega]

theorem hankel (s c : R) (m j : ℕ) :
    K s c (m+j)=K s c m*chain s j+chain s m*(K s c j-c*chain s j) := by
  simp only [K,chain,Nat.cast_add,pow_add]
  ring

theorem rank (s c : R) (m j : ℕ) :
    different s c m j-same s c m j =
      weight j*(K s c m*chain s j+chain s m*(K s c j-c*chain s j)) := by
  rw [← hankel,different,same,weight]
  by_cases h : j=0 <;> simp only [h,if_true,if_false] <;> ring

def action (M : ℕ → ℕ → R) (f : ℕ → R) (N m : ℕ) :=
  ∑ j ∈ range N, M m j * f j

def inner (a f : ℕ → R) (N : ℕ) :=
  ∑ j ∈ range N, weight j * a j * f j

/-- The two-dimensional correction is independent of truncation N. -/
theorem two_coordinates (s c : R) (f : ℕ → R) (N m : ℕ) :
    action (different s c) f N m - action (same s c) f N m =
      K s c m*inner (chain s) f N +
      chain s m*(inner (K s c) f N-c*inner (chain s) f N) := by
  unfold action inner
  rw [← sum_sub_distrib,mul_sum,mul_sum,← sum_sub_distrib,
      mul_sum,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  rw [← sub_mul,rank]
  ring

#print axioms tail_sum
#print axioms full
#print axioms covariance
#print axioms connected_kernel
#print axioms hankel
#print axioms rank
#print axioms two_coordinates
end Column189
