import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace PairScaleCheck146
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev PairFn (ι : Type*) := ι → ι → ℝ
def anti (f : PairFn ι) := ∀ x y, f x y = - f y x
def eraseDiagonal (f : PairFn ι) : PairFn ι := fun x y => if x=y then 0 else f x y
def free (G f : PairFn ι) : PairFn ι := fun x y =>
  ∑ k, (G x k*f k y + G y k*f x k)
def killed (G f : PairFn ι) : PairFn ι := eraseDiagonal (free G (eraseDiagonal f))

theorem free_anti (G f : PairFn ι) (ha : anti f) : anti (free G f) := by
  intro x y
  unfold free
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [ha k y,ha x k]
  ring

theorem erase_anti (f : PairFn ι) (ha : anti f) : eraseDiagonal f = f := by
  funext x y
  by_cases h : x=y
  · subst y
    simpa [eraseDiagonal] using (show (0:ℝ)=f x x by linarith [ha x x])
  · simp [eraseDiagonal,h]

theorem killed_anti (G f : PairFn ι) (ha : anti f) : killed G f=free G f := by
  rw [killed,erase_anti f ha,erase_anti _ (free_anti G f ha)]

def steps (B : PairFn ι → PairFn ι) : ℕ → PairFn ι → PairFn ι
  | 0,f => f
  | n+1,f => B (steps B n f)

theorem all_walk_lengths (G f : PairFn ι) (ha : anti f) (n : ℕ) :
    steps (killed G) n f=steps (free G) n f ∧ anti (steps (free G) n f) := by
  induction n with
  | zero => exact ⟨rfl,ha⟩
  | succ n ih =>
    simp only [steps,ih.1]
    exact ⟨killed_anti G _ ih.2,free_anti G _ ih.2⟩

/-- Recombine the two orientations using symmetric and antisymmetric amplitudes. -/
theorem exchange (direct crossed : ℝ) :
    ((direct+crossed)-(direct-crossed))/2=crossed := by ring

#print axioms free_anti
#print axioms erase_anti
#print axioms killed_anti
#print axioms all_walk_lengths
#print axioms exchange
end PairScaleCheck146
