import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! Collision corrections for one excursion through four sites.
They are identities on labelled landing sites before any averaging. -/
namespace Collision190
open Finset
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V]

def same (a b : V) : ℝ := if a=b then 1 else 0
def three (a b c : V) : ℝ := same a b*same a c
def two (a b c d : V) : ℝ := same a b * same c d
def full (a b c d : V) : ℝ :=
  if (a=b ∧ c=d) ∨ (a=c ∧ b=d) ∨ (a=d ∧ b=c) then 1 else 0

def out (g : V → V → ℝ) (a b c d : V) :=
  if a=b then g c d else if a=c then g b d else if a=d then g b c
  else if b=c then g a d else if b=d then g a c else if c=d then g a b else 0

def pairs (g : V → V → ℝ) (a b c d : V) :=
  same a b*g c d+same a c*g b d+same a d*g b c+
  same b c*g a d+same b d*g a c+same c d*g a b
def triples (g : V → V → ℝ) (a b c d : V) :=
  three a b c*g a d+three a b d*g a c+
  three a c d*g a b+three b c d*g a b

set_option maxHeartbeats 3000000 in
theorem land (g : V → V → ℝ) (sym : ∀ i j, g i j=g j i)
    (diag : ∀ i, g i i=0) (a b c d : V) :
    full a b c d = two a b c d+two a c b d+two a d b c-
      2*three a b c*same a d ∧
    out g a b c d = pairs g a b c d-2*triples g a b c d := by
  by_cases ab : a=b <;> by_cases ac : a=c <;> by_cases ad : a=d <;>
    by_cases bc : b=c <;> by_cases bd : b=d <;> by_cases cd : c=d <;>
    subst_vars <;> simp_all [full,two,three,same,out,pairs,triples] <;>
    ring

theorem two_sums (N M : Finset V) (f : V → ℝ) :
    ∑ x ∈ N, ∑ y ∈ M, same x y*f x = ∑ x ∈ N∩M, f x := by
  rw [show N∩M = N.filter (fun x => x∈M) by ext; simp,sum_filter]
  apply sum_congr rfl
  intro x _
  simp [same]

theorem three_sums (N M L : Finset V) (f : V → ℝ) :
    ∑ x ∈ N, ∑ y ∈ M, ∑ z ∈ L, three x y z*f x = ∑ x ∈ (N∩M)∩L, f x := by
  calc
    _ = ∑ x ∈ N, ∑ y ∈ M, same x y*(∑ z ∈ L, same x z*f x) := by
      simp only [Finset.mul_sum,three,mul_assoc]
    _ = _ := by rw [two_sums,two_sums]

theorem two_pairs (A B C D : Finset V) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, two a b c d =
      ((A∩B).card:ℝ)*(C∩D).card := by
  have e (N M : Finset V) : (∑ x ∈ N, ∑ y ∈ M, same x y) = ((N∩M).card:ℝ) := by
    simpa using two_sums N M (fun _ => 1)
  rw [←e,←e]
  simp only [sum_mul]
  simp only [two,mul_sum]

#print axioms land
#print axioms two_sums
#print axioms three_sums
#print axioms two_pairs
end
end Collision190
