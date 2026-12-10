import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

namespace Dirichlet147
open Polynomial Filter
open scoped BigOperators Topology

/-- Power moments distinguish any finite collection of weights at distinct
shifts. This stops the leading Dirichlet coefficient from vanishing forever. -/
theorem nonzero_shift_moment {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k]
    (j a : ι → k) (hj : Function.Injective j) (ha : ∃ i, a i ≠ 0) :
    ∃ m : ℕ, (∑ i, a i * j i ^ m) ≠ 0 := by
  classical
  by_contra! allzero
  have polys (q : k[X]) : (∑ i, a i * q.eval (j i)) = 0 := by
    induction q using Polynomial.induction_on' with
    | h_add p q hp hq => simp only [Polynomial.eval_add, mul_add, Finset.sum_add_distrib, hp, hq,
        add_zero]
    | h_monomial m c =>
      simp only [Polynomial.eval_monomial]
      calc
        (∑ i, a i * (c * j i^m)) = c * ∑ i, a i*j i^m := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 0 := by rw [allzero, mul_zero]
  obtain ⟨i,hi⟩:=ha
  let q : k[X] := ∏ h ∈ Finset.univ.erase i, (X-C (j h))
  have qval (v : ι) : q.eval (j v) = ∏ h ∈ Finset.univ.erase i, (j v-j h) := by
    simp [q, Polynomial.eval_prod]
  have h := polys q
  rw [Finset.sum_eq_single i] at h
  · rw [qval] at h
    exact (mul_ne_zero hi (Finset.prod_ne_zero_iff.mpr (fun h hh =>
      sub_ne_zero.mpr (fun e => (Finset.mem_erase.mp hh).1 (hj e).symm)))) h
  · intro v _ hvi
    rw [qval, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hvi,Finset.mem_univ _⟩)
      (sub_self (j v)), mul_zero]
  · simp

/-- On s=-m the Dirichlet Taylor kernel is an actual polynomial in v.
At least one such integer slice has a nonzero Taylor coefficient. This
also proves that some coefficient polynomial C_L(s) is not identically zero,
without computing its highest-degree term. -/
noncomputable def integerSlice {ι k : Type*} [Fintype ι] [Field k]
    (Q : ι → k[X]) (shift : ι → k) (m : ℕ) : k[X] :=
  ∑ i, Q i * (1-C (shift i)*X)^m

theorem slice_coefficient {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k]
    (Q : ι → k[X]) (shift : ι → k) (hj : Function.Injective shift)
    (u : k) (hu : u ≠ 0) (nonzero : ∃ i, (Q i).eval u ≠ 0) :
    ∃ m n : ℕ, (integerSlice Q shift m).coeff n ≠ 0 := by
  classical
  have inj : Function.Injective (fun i => 1-shift i*u) := by
    intro i h eqn
    apply hj
    apply mul_right_cancel₀ hu
    exact sub_right_inj.mp eqn
  obtain ⟨m,hm⟩:=nonzero_shift_moment _ _ inj nonzero
  have eval : (integerSlice Q shift m).eval u =
      ∑ i, (Q i).eval u*(1-shift i*u)^m := by
    simp [integerSlice, Polynomial.eval_finset_sum]
  refine ⟨m, ?_⟩
  by_contra! zero
  have pzero : integerSlice Q shift m=0 := Polynomial.ext (fun n => by simp [zero])
  rw [pzero, Polynomial.eval_zero] at eval
  exact hm eval.symm

/-- A nonzero leading coefficient cannot be cancelled by the lower-degree
coefficients coming from the translated recurrence polynomials. -/
theorem top_degree_witness {k : Type*} [Field k] {m : ℕ}
    (lower top : k[X]) (hlo : lower.coeff m = 0) (htop : top.coeff m ≠ 0) :
    lower+top ≠ 0 := by
  intro eqn
  have z := congrArg (fun p : k[X] => p.coeff m) eqn
  simp [hlo] at z
  exact htop z

/-- Positivity suffices to pass from arbitrarily large finite limiting
partial sums to divergence of the full real boundary slope. -/
theorem unbounded_boundary_slope {S : Type*} (l : Filter S) (q : S → ℝ)
    (term : ℕ → S → ℝ) (b : ℕ → ℝ)
    (slope : ∀ n, Tendsto (term n) l (𝓝 (b n)))
    (minor : ∀ N, ∀ᶠ x in l, (∑ n ∈ Finset.range N, term n x) ≤ q x)
    (diverges : ∀ C : ℝ, ∃ N, C < ∑ n ∈ Finset.range N, b n) :
    Tendsto q l atTop := by
  apply tendsto_atTop.2
  intro C
  obtain ⟨N,hN⟩:=diverges C
  have hsum : Tendsto (fun x => ∑ n ∈ Finset.range N, term n x) l
      (𝓝 (∑ n ∈ Finset.range N, b n)) := tendsto_finset_sum _ (fun n _ => slope n)
  filter_upwards [hsum.eventually (lt_mem_nhds hN), minor N] with x hx hq
  exact (le_of_lt hx).trans hq

/-- Geometrically undoing the Ornstein-Zernike decay leaves a polynomial
shift recurrence of the same order at any fixed temperature. -/
theorem rescale_recurrence {k : Type*} [Field k] (r : ℕ) (v : k) (hv : v ≠ 0)
    (a : ℕ → k) (p : ℕ → ℕ → k) (n : ℕ)
    (h : (∑ j ∈ Finset.range (r+1), p j n * a (n+j)) = 0) :
    (∑ j ∈ Finset.range (r+1), (p j n / v^j) * (v^(n+j)*a (n+j))) = 0 := by
  calc
    _ = v^n * ∑ j ∈ Finset.range (r+1), p j n * a (n+j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_add]
      field_simp
      ring
    _ = 0 := by rw [h, mul_zero]

#print axioms nonzero_shift_moment
#print axioms slice_coefficient
#print axioms top_degree_witness
#print axioms unbounded_boundary_slope
#print axioms rescale_recurrence
end Dirichlet147
