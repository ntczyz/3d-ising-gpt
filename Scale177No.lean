import Scale177Cold
namespace Scale177
noncomputable section

def cold_data (x ρ : ℝ) :=
  ∃ b z : ℝ, b ≤ 1/2 ∧ x^6/(1+x^6) ≤ b ∧ z ≤ tail x ∧ ρ*(b*(1-b))=z-b^2

theorem small_upper {x ρ : ℝ} (p : 0<x) (h : x<1)
    (hot_data : ρ ≤ 144*(temp x)^2)
    (cold_data' : x ≤ 1/128 → cold_data x ρ)
    (small : L x ≤ (1/4:ℝ)^8) : ρ ≤ 2304*(L x)^2 := by
  rcases le_total (1/2:ℝ) x with a|a
  · exact hot_data.trans (hot a h le_rfl)
  obtain ⟨b,z,b0,bl,joint,hr⟩ := cold_data' (tiny p a le_rfl small)
  exact (cold_upper p a le_rfl small b0 bl joint hr).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

theorem exponent (d : ℕ) (hd : 2 ≤ d) : 8 ≤ d^3 ∧ 8*d ≤ d^3*2 := by
  have e : 2^2 ≤ d^2 := Nat.pow_le_pow_left hd 2
  have v := Nat.mul_le_mul_right d e
  constructor
  · exact Nat.pow_le_pow_left hd 3
  · rw [pow_succ]
    omega

/-- d independent of K. The hypotheses keep the independent short- and
long-distance estimates visible rather than assuming a fitted scale map. -/
theorem mismatch {x y ρ σ : ℝ} (p : 0<x) (u : x<1) (p' : 0<y) (u' : y<1)
    (base : lower x ≤ ρ) (warm : σ ≤ 144*(temp y)^2)
    (frigid : y ≤ 1/128 → cold_data y σ)
    (d : ℕ) (hd : 2≤d) (rate : L y ≤ (U x)^(d^3)) : σ < ρ^d := by
  have px : 0<U x := mul_pos (by positivity) (by nlinarith)
  have py : 0<L y := div_pos (mul_pos (by positivity) (by nlinarith)) (by positivity)
  have ux := peak x
  obtain ⟨a,b⟩ := exponent d hd
  have sm : L y ≤ (1/4:ℝ)^8 := rate.trans
    ((pow_le_pow_left px.le ux _).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) a))
  have sub := small_upper p' u' warm frigid sm
  have big : (2304:ℝ) < 64^d :=
    lt_of_lt_of_le (by norm_num : (2304:ℝ) < 64^2) (pow_le_pow_right (by norm_num) hd)
  have f := (rho_low p px le_rfl).trans base
  calc
    σ ≤ 2304*(L y)^2 := sub
    _ ≤ 2304*((U x)^(d^3))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left py.le rate _) (by norm_num)
    _ ≤ 2304*(U x)^(8*d) := by
      rw [←pow_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one px.le (by linarith) b) (by norm_num)
    _ < 64^d*(U x)^(8*d) := mul_lt_mul_of_pos_right big (pow_pos px _)
    _ = (64*(U x)^8)^d := by rw [mul_pow,pow_mul]
    _ ≤ ρ^d := pow_le_pow_left (by positivity) f d

#print axioms small_upper
#print axioms mismatch
end
end Scale177
