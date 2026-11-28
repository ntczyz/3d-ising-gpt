import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
namespace Visible30
open scoped BigOperators
-- Each factor may miss a different one of the four measured spins.
theorem missing_spin {Ω : Type*} [Fintype Ω] (s g : Ω → ℝ) (flip : Equiv.Perm Ω)
    (hs : ∀ x, s (flip x) = -s x) (hg : ∀ x, g (flip x)=g x) :
    ∑ x, s x*g x = 0 := by
  have e := Equiv.sum_comp flip (fun x => s x*g x)
  simp only [hs,hg,neg_mul,Finset.sum_neg_distrib] at e
  linarith
theorem visible_factors {Ω I : Type*} [Fintype Ω] (S : Finset I)
    (s : Ω → ℝ) (factor : I → Ω → ℝ) (flip : I → Equiv.Perm Ω)
    (hp : ∀ i ∈ S, ∀ x, 0<factor i x)
    (hs : ∀ i ∈ S, ∀ x, s (flip i x) = -s x)
    (hg : ∀ i ∈ S, ∀ x, factor i (flip i x)=factor i x) :
    ∑ x, s x*Real.log (∏ i ∈ S, factor i x) = 0 := by
  have logs (x : Ω) := Real.log_prod S (fun i => factor i x) (fun i hi => (hp i hi x).ne')
  simp_rw [logs, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  exact missing_spin s (fun x => Real.log (factor i x)) (flip i) (hs i hi)
    (fun x => congrArg Real.log (hg i hi x))
end Visible30

