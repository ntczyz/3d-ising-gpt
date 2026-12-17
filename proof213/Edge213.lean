import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/- The three permutations can be the three positive shifts on a torus.
   The proof also allows coincident bonds with their multiplicities. -/
namespace Sparse213
open Finset
variable {V : Type} [Fintype V]

def active (D : V → Bool) : ℕ := ∑ x : V, (D x).toNat
def outBit (a b : Bool) : ℕ := (a && !b).toNat
def sign (a : Bool) : ℤ := if a then -1 else 1
def outgoing (s : V ≃ V) (D : V → Bool) := ∑ x : V, outBit (D x) (D (s x))
def crossing (s : V ≃ V) (D : V → Bool) := ∑ x : V, (D x != D (s x)).toNat
def total (s : Fin 3 → V ≃ V) (D : V → Bool) := ∑ i, outgoing (s i) D
def inside (s : Fin 3 → V ≃ V) (D : V → Bool) :=
  ∑ i, ∑ x : V, (D x && D (s i x)).toNat
def spinEnergy (s : Fin 3 → V ≃ V) (D : V → Bool) :=
  ∑ i, ∑ x : V, sign (D x) * sign (D (s i x))

theorem cut2 (s : V ≃ V) (D : V → Bool) : crossing s D = 2 * outgoing s D := by
  have eq := s.sum_comp (fun x => (D x).toNat)
  have h : crossing s D + active D =
      (∑ x : V, (D (s x)).toNat) + 2 * outgoing s D := by
    unfold crossing active outgoing
    rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    cases D x <;> cases D (s x) <;> rfl
  change (∑ x : V, (D (s x)).toNat) = active D at eq
  rw [eq, add_comm (active D)] at h
  exact Nat.add_right_cancel h

theorem broken (s : Fin 3 → V ≃ V) (D : V → Bool) :
    total s D + inside s D = 3 * active D := by
  unfold total inside
  rw [← sum_add_distrib]
  calc
    _ = ∑ _i : Fin 3, active D := by
      apply sum_congr rfl
      intro i _
      unfold outgoing active
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      cases D x <;> cases D (s i x) <;> rfl
    _ = _ := by simp

theorem lineEnergy (s : V ≃ V) (D : V → Bool) :
    (∑ x : V, sign (D x) * sign (D (s x))) =
      (Fintype.card V : ℤ) - 4 * (outgoing s D : ℤ) := by
  calc
    _ = ∑ x : V, (1 - 2 * ((D x != D (s x)).toNat : ℤ)) := by
      apply sum_congr rfl
      intro x _
      cases D x <;> cases D (s x) <;> decide
    _ = (Fintype.card V : ℤ) - 2 * (crossing s D : ℤ) := by
      simp [crossing, sum_sub_distrib, ← mul_sum]
    _ = _ := by rw [cut2, Nat.cast_mul, Nat.cast_ofNat]; ring

theorem energy (s : Fin 3 → V ≃ V) (D : V → Bool) :
    spinEnergy s D = 3 * (Fintype.card V : ℤ) - 4 * (total s D : ℤ) := by
  unfold spinEnergy total
  simp_rw [lineEnergy]
  rw [sum_sub_distrib, ← mul_sum, Nat.cast_sum]
  simp

#print axioms cut2
#print axioms broken
#print axioms lineEnergy
#print axioms energy
end Sparse213
