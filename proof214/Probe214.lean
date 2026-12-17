import Gap214
namespace Boundary214
noncomputable section

def coeff (r : ℝ) (j : ℕ) := r^j*((1-r)/(1-r^(j+1)))^2

theorem coeffBound (j : ℕ) (r : ℝ) (hr : 0<r) (hu : r<1) :
    0 ≤ coeff r j ∧ coeff r j ≤ 1 := by
  have a : r^(j+1) ≤ r := by simpa using (pow_le_pow_of_le_one hr.le hu.le
      (show 1≤ j+1 by omega))
  have h : 0 < 1-r^(j+1) := by linarith
  have b : 0 ≤ (1-r)/(1-r^(j+1)) := div_nonneg (by linarith) h.le
  have d : (1-r)/(1-r^(j+1)) ≤ 1 := (div_le_one h).mpr (by linarith)
  unfold coeff
  exact ⟨by positivity,mul_le_one (pow_le_one j hr.le hu.le)
    (sq_nonneg _) (pow_le_one 2 b d)⟩

theorem transfer (j : ℕ) (r : ℝ) (hr : 0<r) (hu : r<1) (n : ℕ) :
    scale r n * (r^n)^j = coeff r j * scale (r^(j+1)) n := by
  have p : 0 < 1-r^(j+1) := sub_pos.mpr (pow_lt_one hr.le hu (by omega))
  unfold coeff scale
  rw [show (r^(j+1))^n = r^n*(r^n)^j by
    rw [←pow_mul,mul_comm,pow_mul,pow_succ']]
  field_simp
  ring

def probe (c : ℝ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0,j => f j
  | k+1,j => (1-c^2)*probe c f k j + 2*c*probe c f k (j+1)-probe c f k (j+2)

theorem freqBound (j k : ℕ) (c : ℝ) (f : ℕ → ℝ) (D : ℝ) (l : 0≤c) (u : c≤1)
    (h : ∀ i, j ≤ i → i ≤ j+2*k → |f i| ≤ D) : |probe c f k j| ≤ 3^k*D := by
  induction k generalizing j with
  | zero => simpa [probe] using h j le_rfl (by omega)
  | succ k ih =>
    have a := ih j (by intro i hi hu; exact h i hi (by omega))
    have b := ih (j+1) (by intro i hi hu; exact h i (by omega) (by omega))
    have d := ih (j+2) (by intro i hi hu; exact h i (by omega) (by omega))
    have p : 0 ≤ 1-c^2 := by nlinarith
    have x : 0 ≤ 3^k*D := (abs_nonneg _).trans a
    rw [probe,pow_succ (3:ℝ) k]
    refine le_trans (abs_sub _ _) ?_
    refine le_trans (add_le_add_right (abs_add _ _) _) ?_
    rw [abs_mul,abs_mul,abs_of_nonneg p,abs_of_nonneg (by positivity : 0 ≤ 2*c)]
    linarith only [mul_le_mul_of_nonneg_left a p,
      mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*c),d,
      mul_nonneg (sq_nonneg (1-c)) x]

theorem probeSum (k j : ℕ) (c r : ℝ) (b f : ℕ → ℝ)
    (h : ∀ i, HasSum (fun n => b n*(r^n)^i) (f i)) :
    HasSum (fun n => b n*(r^n)^j*(bump r c n)^k) (probe c f k j) := by
  induction k generalizing j with
  | zero => simpa [probe] using h j
  | succ k ih =>
    rw [probe]
    apply ((((ih j).mul_left (1-c^2)).add ((ih (j+1)).mul_left (2*c))).sub
      (ih (j+2))).congr_fun
    intro n
    simp only [pow_succ]
    unfold bump
    ring

#print axioms coeffBound
#print axioms transfer
#print axioms freqBound
#print axioms probeSum
end
end Boundary214
