import LebowitzPairs136
import PlaneLibrary134
import PairBound136

namespace PhysicalPair136
open GraphSources105 GibbsMono105
open scoped BigOperators
noncomputable section
variable {V I : Type*} [Fintype V] [LinearOrder V] [DecidableEq I]

def two (E : Finset I) (a b : I → V) (K : ℝ) (i j : V) :=
  corr E a b K (ends i j)

def cov (E : Finset I) (a b : I → V) (K : ℝ) (i j k l : V) :=
  corr E a b K (fun v => ends i j v+ends k l v) -
    two E a b K i j * two E a b K k l

theorem covariance_bounds (E : Finset I) (a b : I → V) (K : ℝ) (hk : 0≤K) (i j k l : V) :
    0≤cov E a b K i j k l ∧ cov E a b K i j k l ≤
    two E a b K i k*two E a b K j l + two E a b K i l*two E a b K j k := by
  refine ⟨PlaneLibrary134.pair_covariance_nonneg E a b K hk i j k l,?_⟩
  have h := LebowitzPairs136.gibbs_four E a b i j k l K hk
  dsimp only [cov,two,corr] at *
  linarith

theorem two_nonneg (E : Finset I) (a b : I → V) (K : ℝ) (hk : 0≤K) (i j : V) :
    0≤two E a b K i j := by
  rw [two,corr,exact_correlation]
  have hu : 0≤Real.tanh K := by
    rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq]
    exact div_nonneg (div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
      (by norm_num)) (Real.cosh_pos _).le
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro f _
    dsimp only
    split_ifs <;> positivity
  · exact le_trans zero_le_one (vacuum_ge_one E a b _ hu)

/-- Concrete sharp row bound with every correlation given by an actual Gibbs
    spin sum, for an arbitrary finite graph with indexed bonds. -/
theorem physical_row (E : Finset I) (a b : I → V) (K : ℝ) (hk : 0≤K)
    (i j : V) (χ : ℝ) (row : ∀ k, ∑ l, two E a b K k l ≤ χ) :
    (∑ k, ∑ l, if k<l then cov E a b K i j k l else 0) +
    ∑ k, two E a b K i k*two E a b K j k ≤ χ^2 :=
  PairBound136.lebowitz_row _ _ _ _ _ (two_nonneg E a b K hk)
    (fun k l _ => (covariance_bounds E a b K hk i j k l).2) row

#print axioms covariance_bounds
#print axioms two_nonneg
#print axioms physical_row
end
end PhysicalPair136
