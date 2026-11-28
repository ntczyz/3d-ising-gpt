import Mathlib.Algebra.Polynomial.Roots

namespace UniformZeros101
open Polynomial
variable {K : Type*} [Field K]

theorem distinct_root_bound (p : Polynomial K) (hp : p ≠ 0) (S : Finset K)
    (h : ∀ x ∈ S, p.eval x = 0) : S.card ≤ p.natDegree := by
  classical
  apply Polynomial.card_le_degree_of_subset_roots
  intro x hx
  exact (Polynomial.mem_roots hp).2 (h x hx)

-- P is a polynomial in the response coordinate Y with polynomial
-- coefficients in x. Evaluate the x coefficients first and then substitute Y.
-- At a zero of the response, the only surviving term is its constant
-- coefficient polynomial P.coeff 0.
theorem implicit_root_bound (P : Polynomial (Polynomial K))
    (hp : P.coeff 0 ≠ 0) (f : K → K) (S : Finset K)
    (eqn : ∀ x ∈ S, (P.map (Polynomial.evalRingHom x)).eval (f x) = 0)
    (zeros : ∀ x ∈ S, f x = 0) : S.card ≤ (P.coeff 0).natDegree := by
  apply distinct_root_bound _ hp S
  intro x hx
  have h := eqn x hx
  rw [zeros x hx, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h
  exact h

-- Even when the polynomial depends on the family index, a uniform bound D
-- on the x-degree of the nonzero constant term precludes unbounded zero counts.
theorem no_bounded_implicit_family {I : Type*} (D : Nat)
    (P : I → Polynomial (Polynomial K)) (f : I → K → K) (S : I → Finset K)
    (nz : ∀ i, (P i).coeff 0 ≠ 0)
    (deg : ∀ i, ((P i).coeff 0).natDegree ≤ D)
    (eqn : ∀ i x, x ∈ S i → ((P i).map (Polynomial.evalRingHom x)).eval (f i x) = 0)
    (zeros : ∀ i x, x ∈ S i → f i x = 0)
    (many : ∃ i, D < (S i).card) : False := by
  obtain ⟨i,hi⟩ := many
  exact (not_le_of_gt hi) ((implicit_root_bound (P i) (nz i) (f i) (S i)
    (eqn i) (zeros i)).trans (deg i))
end UniformZeros101
