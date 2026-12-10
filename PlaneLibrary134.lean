import GibbsMono105
import PlaneRenewal120

namespace PlaneLibrary134
open GraphSources105 GibbsMono105
open scoped BigOperators

/-- External correlation libraries often index a spin product by this finite set. -/
def oddSites {V : Type*} [Fintype V] (p : V → ℕ) : Finset V :=
  Finset.univ.filter (fun x => p x % 2 = 1)

theorem oddSites_add {V : Type*} [Fintype V] [DecidableEq V] (p q : V → ℕ) :
    oddSites (fun x => p x + q x) = symmDiff (oddSites p) (oddSites q) := by
  ext x
  simp only [Finset.mem_symmDiff, oddSites, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

theorem spinProduct_oddSites {V : Type*} [Fintype V] (p : V → ℕ) (σ : V → Bool) :
    chi p σ = ∏ x ∈ oddSites p, Incident102.sign (σ x) := by
  classical
  rw [oddSites, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro x _
  cases h : σ x <;> simp only [Incident102.sign, h, Bool.false_eq_true, if_false,
    if_true, one_pow, ite_self]
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (p x) with hp | hp <;> simp [hp]

/-- Connected correlation of two spin pairs in a finite zero-field ferromagnet.
    Coincident endpoints are allowed. -/
theorem pair_covariance_nonneg {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
    (E : Finset I) (a b : I → V) (K : ℝ) (hk : 0 ≤ K) (i j u v : V) :
    0 ≤ corr E a b K (fun x => ends i j x + ends u v x)
      - corr E a b K (ends i j) * corr E a b K (ends u v) :=
  PlaneRenewal120.physical_covariance E a b K hk _ _ (GibbsMono105.vacuum E a b K)

#print axioms pair_covariance_nonneg
#print axioms oddSites_add
#print axioms spinProduct_oddSites
end PlaneLibrary134
