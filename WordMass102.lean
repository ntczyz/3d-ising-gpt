import FourFunctions102

namespace WordMass102
open FourFunctions102

theorem bound_total (r : ℕ) (w : Cube r → ℝ) (B : ℝ) (h : ∀ x, w x ≤ B) :
    total r w ≤ 2^r*B := by
  induction r generalizing B with
  | zero => simpa [total] using h ()
  | succ r ih =>
    calc
      _ ≤ 2^r*(B+B) := ih _ _ (fun x => add_le_add (h (false,x)) (h (true,x)))
      _ = _ := by rw [pow_succ]; ring

/-- Only the factors incident to the word enter this exponent. -/
theorem energy_ratio (K N a b : ℝ) (hK : 0≤K) (ha : a≤N) (hb : -N≤b) :
    Real.exp (K*a) ≤ Real.exp (2*K*N) * Real.exp (K*b) := by
  rw [←Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_nonneg hK (sub_nonneg.mpr ha),mul_nonneg hK (sub_nonneg.mpr hb)]

theorem word_mass (r : ℕ) (w : Cube r → ℝ) (word : Cube r) (q : ℝ)
    (hq : 0<q) (h : ∀ x, w x ≤ q*w word) (hz : 0<total r w) :
    1/(2^r*q) ≤ w word /total r w := by
  apply (div_le_div_iff (mul_pos (by positivity) hq) hz).2
  have result := bound_total r w _ h
  linarith only [result]

theorem marginal_word_mass {ι : Type*} (s : Finset ι) (r : ℕ)
    (w : ι → Cube r → ℝ) (word : Cube r) (q : ℝ) (hq : 0<q)
    (h : ∀ i∈s, ∀ x, w i x ≤ q*w i word)
    (hz : 0<s.sum (fun i => total r (w i))) :
    1/(2^r*q) ≤ s.sum (fun i => w i word)/s.sum (fun i => total r (w i)) := by
  have b := Finset.sum_le_sum (fun i hi => bound_total r (w i) _ (h i hi))
  apply (div_le_div_iff (mul_pos (by positivity) hq) hz).2
  simp only [←mul_assoc,←Finset.mul_sum] at b
  linarith only [b]

end WordMass102
