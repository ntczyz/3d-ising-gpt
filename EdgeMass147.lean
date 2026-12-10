import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace EdgeMass147
open scoped BigOperators

/-- A finite combination of bounded Borel functions on the unit interval.
This language suffices for the comparison in an arbitrary positive measure. -/
inductive Test where
  | power : ℕ → Test
  | edge : ℝ → Test
  | add : Test → Test → Test
  | scale : ℝ → Test → Test

noncomputable def value (x : ℝ) : Test → ℝ
  | .power n => x^n
  | .edge c => if c ≤ x then 1 else 0
  | .add f g => value x f + value x g
  | .scale a f => a * value x f

/-- Integration with respect to a measure has these values if m are its
Hausdorff moments and mass its upper closed-interval probabilities. -/
noncomputable def integrate (m : ℕ → ℝ) (mass : ℝ → ℝ) : Test → ℝ
  | .power n => m n
  | .edge c => mass c
  | .add f g => integrate m mass f + integrate m mass g
  | .scale a f => a * integrate m mass f

def Positive (m : ℕ → ℝ) (mass : ℝ → ℝ) : Prop :=
  ∀ f g : Test, (∀ x : ℝ, 0 ≤ x → x ≤ 1 → value x f ≤ value x g) →
    integrate m mass f ≤ integrate m mass g

theorem moment_tail (m : ℕ → ℝ) (mass : ℝ → ℝ) (pos : Positive m mass)
    {c : ℝ} (hc : 0 ≤ c) (n p : ℕ) :
    c^n * mass c ≤ m n ∧ m (n*(p+1)) ≤ mass c + (c^n)^p * m n := by
  constructor
  · apply pos (.scale (c^n) (.edge c)) (.power n)
    intro x hx _
    simp only [value]
    split_ifs with h
    · rw [mul_one]
      exact pow_le_pow_left hc h n
    · rw [mul_zero]
      exact pow_nonneg hx _
  · apply pos (.power (n*(p+1))) (.add (.edge c) (.scale ((c^n)^p) (.power n)))
    intro x hx hx1
    simp only [value]
    split_ifs with h
    · have H : x^(n*(p+1)) ≤ 1 := pow_le_one _ hx hx1
      have N : 0 ≤ (c^n)^p*x^n := by positivity
      linarith
    · rw [zero_add, pow_mul, pow_succ]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx _)
      exact pow_le_pow_left (pow_nonneg hx _)
        (pow_le_pow_left hx (le_of_not_ge h) n) _

/-- The positivity premise is verified explicitly for every nonnegative
finite transfer-spectrum distribution. No limit or cutoff smoothness enters. -/
theorem positive_atomic {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    Positive (fun n => ∑ i ∈ s, w i*(x i)^n)
      (fun c => ∑ i ∈ s, w i*(if c≤x i then 1 else 0)) := by
  let m : ℕ → ℝ := fun n => ∑ i ∈ s, w i*(x i)^n
  let tails : ℝ → ℝ := fun c => ∑ i ∈ s, w i*(if c≤x i then 1 else 0)
  have calcI (f : Test) : integrate m tails f = ∑ i ∈ s, w i*value (x i) f := by
    induction f with
    | power _ => rfl
    | edge _ => rfl
    | add f g hf hg => simp only [integrate, value, hf, hg, mul_add, Finset.sum_add_distrib]
    | scale a f hf =>
      simp only [integrate,value,hf,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
  change Positive m tails
  intro f g hfg
  rw [calcI,calcI]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (hfg (x i) (hx i hi).1 (hx i hi).2) (hw i hi)

/-- Strict domination of the discarded low spectrum yields a uniform
positive fraction in the edge window, even with different OZ constants. -/
theorem separate_constants (mass smallMoment largeMoment profile low high loss : ℝ)
    (hprofile : 0 ≤ profile) (hloss : 0 ≤ loss)
    (small : smallMoment ≤ high*profile) (large : low*profile ≤ largeMoment)
    (tail : largeMoment ≤ mass + loss*smallMoment) (choice : loss*high ≤ low/2) :
    (low/2)*profile ≤ mass := by
  have hs := mul_le_mul_of_nonneg_left small hloss
  have hc := mul_le_mul_of_nonneg_right choice hprofile
  nlinarith only [hs,hc,large,tail]

/-- A leading subanalytic power times a nonnegative logarithmic power cannot
be comparable with epsilon² / log(1/epsilon)². On epsilon=exp(-n)
the ratio becomes n^(k+2) b^n for a positive constant b. -/
theorem no_constructible_lead (k : ℕ) (b lo hi : ℝ) (hb : 0 ≤ b) (hlo : 0 < lo) :
    ¬ (∀ᶠ n : ℕ in Filter.atTop, lo ≤ (n:ℝ)^(k+2)*b^n ∧ (n:ℝ)^(k+2)*b^n ≤ hi) := by
  intro h
  by_cases small : b < 1
  · have cv := tendsto_pow_const_mul_const_pow_of_lt_one (k+2) hb small
    obtain ⟨n,hn,hlt⟩ := (h.and (cv.eventually (gt_mem_nhds hlo))).exists
    exact (not_lt_of_ge hn.1) hlt
  · obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 h
    obtain ⟨M,hM⟩ := exists_nat_gt hi
    let n:=max (max N M) 1
    have hn : 1 ≤ n := le_max_right _ _
    have nr : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have nb : 1 ≤ b^n := one_le_pow_of_one_le (le_of_not_gt small) _
    have np : (n:ℝ) ≤ (n:ℝ)^(k+2) := by
      calc
        _ = (n:ℝ)^1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right nr (by omega)
    have hhi : (n:ℝ) ≤ hi := np.trans ((le_mul_of_one_le_right
      (pow_nonneg (le_trans zero_le_one nr) _) nb).trans
      (hN n ((le_max_left N M).trans (le_max_left _ 1))).2)
    have m_le_n : M ≤ n := (le_max_right N M).trans (le_max_left _ 1)
    have mr : (M:ℝ) ≤ n := by exact_mod_cast m_le_n
    exact (not_lt_of_ge (mr.trans hhi)) hM

#print axioms moment_tail
#print axioms positive_atomic
#print axioms separate_constants
#print axioms no_constructible_lead
end EdgeMass147
