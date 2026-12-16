import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring

namespace Stack205
open Polynomial Filter
open scoped Topology
noncomputable section
variable {F : Type*} [NormedField F] [CharZero F]

/-- This also works for p-adic absolute values. No lower bound on every
    value is needed, and the polynomial may have infinitely many small values. -/
theorem poly_escape (p : Polynomial F) (hp : p ≠ 0) :
    ¬ Tendsto (fun r : ℕ => p.eval (2*(r:F))) atTop (𝓝 0) := by
  intro vanish
  generalize hd : p.natDegree = d
  induction d using Nat.strong_induction_on generalizing p with
  | h d ih =>
    let q := p.comp (X + C 2)
    have step (r : ℕ) : q.eval (2*(r:F)) = p.eval (2*((r+1:ℕ):F)) := by
      simp only [q,eval_comp,eval_add,eval_X,eval_C,Nat.cast_add,Nat.cast_one]
      congr 1
      ring
    have shifted : Tendsto (fun r : ℕ => q.eval (2*(r:F))) atTop (𝓝 0) := by
      simp_rw [step]
      exact vanish.comp (tendsto_add_atTop_nat 1)
    by_cases same : p=q
    · have steady (r : ℕ) : p.eval (2*(r:F)) = p.eval 0 := by
        induction r with
        | zero => simp
        | succ r hr =>
          rw [←step r,←same,hr]
      have val : p.eval 0 = 0 := by
        apply tendsto_nhds_unique _ vanish
        simp_rw [steady]
        exact tendsto_const_nhds
      have one : Function.Injective (fun r : ℕ => 2*(r:F)) := by
        intro i j eq
        exact Nat.cast_injective (mul_left_cancel₀ (by norm_num : (2:F) ≠ 0) eq)
      apply hp
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply (Set.infinite_range_of_injective one).mono
      rintro _ ⟨r,rfl⟩
      exact (steady r).trans val
    · have lc : q.leadingCoeff = p.leadingCoeff := by
        dsimp only [q]
        rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero),leadingCoeff_X_add_C,one_pow,mul_one]
      have nq : q ≠ 0 := leadingCoeff_ne_zero.mp (by rw [lc]; exact leadingCoeff_ne_zero.mpr hp)
      have deg : p.degree = q.degree := by
        rw [degree_eq_natDegree hp,degree_eq_natDegree nq]
        simp only [q,natDegree_comp,natDegree_X_add_C,mul_one]
      have ne := sub_ne_zero.mpr same
      have lt := natDegree_lt_natDegree ne (degree_sub_lt deg hp lc.symm)
      rw [hd] at lt
      apply ih _ lt (p-q) ne _ rfl
      simp only [eval_sub]
      simpa only [sub_zero] using vanish.sub shifted

#print axioms poly_escape
end
end Stack205
