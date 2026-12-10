import Mathlib.LinearAlgebra.LinearIndependent
import Mathlib.Data.Finset.Lattice
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

namespace HardCoreFront133
open scoped BigOperators

/-- A nonzero arrival with all earlier arrivals zero certifies linear
independence; the vectors are arbitrary functions, including finitely
supported real wave functions on an infinite configuration space. -/
theorem triangular_witness {X : Type*} (v : ℕ → X → ℝ) (x : ℕ → X)
    (arrive : ∀ n, v n (x n) ≠ 0)
    (before : ∀ j n, j < n → v j (x n) = 0) :
    LinearIndependent ℝ v := by
  classical
  apply linearIndependent_iff'.2
  intro s
  induction s using Finset.induction_on_max with
  | h0 => simp
  | step n s lt ih =>
    intro g h i hi
    have hn : n ∉ s := fun hn => (lt_irrefl n) (lt n hn)
    rw [Finset.sum_insert hn] at h
    have vanish : (∑ j ∈ s, g j * v j (x n)) = 0 :=
      Finset.sum_eq_zero (fun j hj => by rw [before j n (lt j hj), mul_zero])
    have heval := congrFun h (x n)
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, vanish, add_zero] at heval
    have gn : g n = 0 := (mul_eq_zero.mp heval).resolve_right (arrive n)
    rw [gn, zero_smul, zero_add] at h
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact gn
    · exact ih g h i hi

#print axioms triangular_witness

/-- A moment sequence represented by an independent real Gram family has
no linear recurrence on its shifts. Only shifts indexed by s are needed. -/
theorem independent_gram_no_recurrence
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v : ℕ → V} (lin : LinearIndependent ℝ v) (a : ℕ → ℝ)
    (gram : ∀ i j, inner (v i) (v j) = a (i+j))
    (s : Finset ℕ) (c : ℕ → ℝ)
    (rel : ∀ i ∈ s, ∑ j ∈ s, c j * a (i+j) = 0) :
    ∀ j ∈ s, c j = 0 := by
  classical
  let u := ∑ j ∈ s, c j • v j
  have orth : ∀ i ∈ s, inner (v i) u = (0 : ℝ) := by
    intro i hi
    simpa only [u, inner_sum, real_inner_smul_right, gram] using rel i hi
  have normZero : inner u u = (0 : ℝ) := by
    change inner (∑ j ∈ s, c j • v j) u = (0 : ℝ)
    rw [sum_inner]
    exact Finset.sum_eq_zero (fun j hj => by rw [real_inner_smul_left, orth j hj, mul_zero])
  exact linearIndependent_iff'.1 lin s c ((inner_self_eq_zero).mp normZero)

#print axioms independent_gram_no_recurrence

end HardCoreFront133
