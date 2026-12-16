import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Loop188

/-- For A = ∑ a(n)t^(2n), G = t A'/A = ∑ g(n)t^(2n), the coefficient
    condition below is A G = t A'. No 2-edge cycles on a simple graph. -/
def logCondition (a g : ℕ → ℚ) (n : ℕ) : Prop :=
  ∑ i in Finset.range (n+1), a i * g (n-i) = 2*n*a n

theorem logCorrection (a g : ℕ → ℚ)
    (a0 : a 0 = 1) (a1 : a 1 = 0)
    (h : ∀ n ≤ 5, logCondition a g n) :
    g 2 = 4*a 2 ∧ g 3 = 6*a 3 ∧
    g 4 = 8*(a 4 - (a 2)^2/2) ∧ g 5 = 10*(a 5 - a 2*a 3) := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  norm_num [logCondition, Finset.sum_range_succ,a0,a1] at h0
  norm_num [logCondition, Finset.sum_range_succ,a0,a1,h0] at h1
  norm_num [logCondition, Finset.sum_range_succ,a0,a1,h0,h1] at h2 h3
  norm_num [logCondition, Finset.sum_range_succ,a0,a1,h0,h1,h2,h3] at h4 h5
  refine ⟨h2,h3,?_,?_⟩
  · have step : g 4 = 8*a 4 - a 2 * (4*a 2) := by
      rw [← h4]
      ring
    rw [step]
    ring
  · have step : g 5 = 10*a 5 - a 3 * (4*a 2) - a 2*(6*a 3) := by
      rw [← h5]
      ring
    rw [step]
    ring

/-- At order 10, two cycle lengths 4,6 distinguish the two factors.
    Simple cycles contribute once. Edge-overlap pairs do not form a
    square-free 10-edge graph. Each triple union is counted once in A
    and thrice in the product. Uncorrected multiplicity-one pairs cancel. -/
theorem multiplicity (p10 single triple collision : ℚ) :
    (p10+single+triple) - (single+3*triple+collision)
      = p10 - collision - 2*triple := by ring

/-- Formal odd coefficients u_{2i+1} from Φ_{2n} (per-site log correction). -/
def odd (φ : ℕ → ℚ) (i : ℕ) :=
    (if i=0 then (1:ℚ) else 0) + (2*(i+1)*φ (i+1) - 2*i*φ i)/3

def zeroCoeff (φ : ℕ → ℚ) (n : ℕ) :=
    -(∑ i in Finset.range n, odd φ i * odd φ (n-1-i))

/-- The lattice counts enter here as hypotheses, not Lean enumerations. -/
theorem bulk (φ : ℕ → ℚ)
    (h1 : φ 1 = 0) (h2 : φ 2 = 3) (h3 : φ 3 = 22)
    (h4 : φ 4 = 207 - (36 + 3)/2)
    (h5 : φ 5 = 2412 - (324+48+36) - 2*12) :
    φ 4 = 375/2 ∧ φ 5 = 1980 ∧ odd φ 4 = 6100 ∧
    zeroCoeff φ 4 = -1232 ∧ zeroCoeff φ 5 = -17448 := by
  norm_num [zeroCoeff, odd, Finset.sum_range_succ, h1,h2,h3,h4,h5]

#print axioms logCorrection
#print axioms multiplicity
#print axioms bulk
end Loop188
