import Mathlib.Data.Complex.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace ColumnBound142
open scoped BigOperators

def factorialTable (n : ℕ) : Array ℕ := Id.run do
  let mut f := #[1]
  for i in [:n] do f := f.push ((i+1)*f[i]!)
  return f

def chooseFrom (f : Array ℕ) (n k : ℕ) : ℕ :=
  if k ≤ n then f[n]! / (f[k]! * f[n-k]!) else 0

/-- Integer numerator before dividing by 2*500^(2m). The unrestricted
return moments and nonbacktracking polynomial coefficients are formed here. -/
def weightedReturns (m : ℕ) : ℤ := Id.run do
  let f := factorialTable (2*m)
  let C := chooseFrom f
  let mut moments : Array ℤ := #[]
  for k in [:m+1] do
    let mut middle := 0
    for j in [:k+1] do middle := middle + (C k j)^2 * C (2*j) j
    moments := moments.push (C (2*k) k * middle : ℕ)
  let mut last : ℤ := 1
  let mut sum : ℤ := 0
  for k in [1:m+1] do
    let mut next : ℤ := 0
    for j in [:k+1] do
      next := next + (-5 : ℤ)^j * C (2*k-j) j * moments[k-j]!
    sum := sum + (next-last) * 97^(2*k) * 500^(2*(m-k))
    last := next
  return sum

theorem finite_return_bound :
    100 * weightedReturns 160 < 11*(500:ℤ)^320 := by native_decide

theorem geometric_tail :
    (3000:ℕ)*10000*97^322 < 5*591*100^322 := by decide

theorem radius :
    Real.exp (7/125) * (5723/31250:ℝ) ≤ 97/500 := by
  have h := Real.add_one_le_exp (-(7/125:ℝ))
  rw [Real.exp_neg] at h
  have p : 0 < Real.exp (7/125) := Real.exp_pos _
  have h' := mul_le_mul_of_nonneg_right h p.le
  rw [inv_mul_cancel (ne_of_gt p)] at h'
  linarith

/-- Remove an exponential marking on terms whose transverse degree is
at least k. The support threshold itself may depend on its geometry. -/
theorem remove_mark {ι : Type*} (S : Finset ι) (w : ι → ℝ) (h : ι → ℕ)
    (ρ : ℝ) (k : ℕ) (hr : 1 ≤ ρ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hk : ∀ i ∈ S, k ≤ h i) :
    ρ^k * (∑ i ∈ S, w i) ≤ ∑ i ∈ S, ρ^(h i)*w i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right hr (hk i hi)) (hw i hi)

/-- Parity across a bridge forces every used bridge to occur at least twice. -/
theorem bridge_use (n : ℕ) (hp : 0 < n) (he : Even n) : 2 ≤ n := by
  obtain ⟨a,ha⟩ := he
  omega

#print axioms finite_return_bound
#print axioms geometric_tail
#print axioms radius
#print axioms remove_mark
#print axioms bridge_use
end ColumnBound142
