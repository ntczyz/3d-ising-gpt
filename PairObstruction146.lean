import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace PairObstruction146
open scoped BigOperators
open Filter

/-- The nearest-neighbour equation at the origin removes the off-diagonal
Green function from the return amplitude of the killed relative walk. -/
theorem dipole {k : Type*} [Field k] [CharZero k] (z g h : k) (hg : g≠0)
    (row : z*g-8*h=1) :
    g-h^2/g=(1-z^2/64)*g+z/32-1/(64*g) := by
  have he : h=(z*g-1)/8 := by linear_combination -row/8
  rw [he]
  field_simp
  ring

/-- Clearing the scalar collision gives an algebraic extension of the free
Green function. This representation survives the non-D-finiteness test. -/
theorem algebraic_system {k : Type*} [Field k] [CharZero k] (z g r : k) (hg : g≠0)
    (hr : r=(1-z^2/64)*g+z/32-1/(64*g)) :
    64*g*r=(64-z^2)*g^2+2*z*g-1 := by
  rw [hr]
  field_simp
  ring

/-- After clearing common denominators the reciprocal monodromy branches
can be separated one by one by evaluation at their distinct poles. -/
theorem isolate_pole {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k]
    (p c : ι → k) (inj : Function.Injective p)
    (clearEq : ∀ x : k, (∑ j : ι, c j * ∏ h ∈ Finset.univ.erase j,(x-p h))=0)
    (i : ι) : c i=0 := by
  classical
  have eq := clearEq (p i)
  rw [Finset.sum_eq_single i] at eq
  · apply (mul_eq_zero.mp eq).resolve_right
    apply Finset.prod_ne_zero_iff.mpr
    intro h hh
    exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hh).1 (inj he).symm)
  · intro j _ hji
    have hz : (∏ h ∈ Finset.univ.erase j,(p i-p h))=0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hji,Finset.mem_univ _⟩) (sub_self _)
    rw [hz,mul_zero]
  · simp

/-- The cleared rational-function relation only has to hold on the image
of a nonconstant analytic branch, an infinite set. -/
theorem isolate_on_infinite {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k]
    (p c : ι → k) (inj : Function.Injective p) (S : Set k) (hs : S.Infinite)
    (rel : ∀ x ∈ S, (∑ j : ι, c j * ∏ h ∈ Finset.univ.erase j,(x-p h))=0) :
    ∀ i, c i=0 := by
  classical
  let P : Polynomial k := ∑ j : ι, Polynomial.C (c j) *
    ∏ h ∈ Finset.univ.erase j, (Polynomial.X-Polynomial.C (p h))
  have ev (x : k) : P.eval x=∑ j : ι, c j*∏ h ∈ Finset.univ.erase j,(x-p h) := by
    simp [P,Polynomial.eval_finset_sum,Polynomial.eval_prod]
  have z : P=0 := Polynomial.eq_zero_of_infinite_isRoot P
    (hs.mono (fun x hx => (ev x).trans (rel x hx)))
  apply isolate_pole p c inj
  intro x
  rw [←ev,z,Polynomial.eval_zero]

/-- No finite list of polynomial-coefficient derivative columns can become
dependent along a subsequence approaching a nonsingular sample matrix. -/
theorem ode_sample_limit {S : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : Filter S) (A : S → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (hb : B.det ≠ 0)
    (h : ∀ i j, Tendsto (fun s => A s i j) l (nhds (B i j))) :
    ∀ᶠ s in l, ∀ c : ι → ℝ, (A s).mulVec c=0 → c=0 := by
  classical
  have cv : Tendsto (fun s => (A s).det) l (nhds B.det) := by
    simp only [Matrix.det_apply']
    apply tendsto_finset_sum
    intro σ _
    apply Filter.Tendsto.const_mul
    apply tendsto_finset_prod
    exact fun i _ => h (σ i) i
  filter_upwards [cv.eventually_ne hb] with s hs
  have unit := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hs)
  intro c zero
  apply Matrix.mulVec_injective_iff_isUnit.mpr unit
  simpa using zero

#print axioms dipole
#print axioms algebraic_system
#print axioms isolate_pole
#print axioms isolate_on_infinite
#print axioms ode_sample_limit
end PairObstruction146
