import Recover176Difference
namespace Recover176
open InverseLimit148 Finset Filter
open scoped BigOperators Topology
noncomputable section

theorem atom_tail (d q k j r : ℕ) (hj : k*q ≤ j)
    {x : ℝ} (p : 0 < x) (u : x ≤ 1) :
    (k:ℝ)^q * (x^(d*r)*(1-x^d)^j) ≤ (x⁻¹)^(d*q) := by
  have h := pow_le_one d p.le u
  have y := sub_nonneg.mpr h
  have z := pow_pos p d
  have a := geom_tail k _ z h
  have b : (k:ℝ)*(1-x^d)^k ≤ (x⁻¹)^d := by
    rw [inv_pow,←one_div,le_div_iff z]
    rw [mul_right_comm]
    exact (le_add_of_nonneg_right (pow_nonneg y k)).trans a
  have c : x^(d*r)*(1-x^d)^j ≤ (1-x^d)^(k*q) :=
    (mul_le_of_le_one_left (pow_nonneg y _) (pow_le_one _ p.le u)).trans
      (pow_le_pow_of_le_one y (sub_le_self _ z.le) hj)
  rw [pow_mul (x⁻¹)]
  apply le_trans _ (pow_le_pow_left (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg y _)) b q)
  rw [mul_pow,←pow_mul (1-x^d)]
  exact mul_le_mul_of_nonneg_left c (pow_nonneg (Nat.cast_nonneg k) _)

theorem finite_tail (μ : Spectrum) (d q k j r : ℕ) (hj : k*q ≤ j) :
    (k:ℝ)^q * dif (stride d (moment μ)) j r ≤ invMoment μ (d*q) := by
  rw [dif_eq,invMoment,avg,avg,mul_sum]
  apply sum_le_sum
  intro i h
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (atom_tail d q k j r hj (μ.pos i h) (μ.unit i h))
    (μ.nonneg i h)

theorem tendsto_dif {C : ℕ → ℝ} {D : ℕ → ℕ → ℝ}
    (h : ∀ n,Tendsto (fun l => D l n) atTop (𝓝 (C n))) (j r : ℕ) :
    Tendsto (fun l => dif (D l) j r) atTop (𝓝 (dif C j r)) := by
  induction j generalizing r with
  | zero => exact h r
  | succ j ih => exact (ih r).sub (ih (r+1))

theorem tendsto_sum {C : ℕ → ℝ} {D : ℕ → ℕ → ℝ}
    (h : ∀ n,Tendsto (fun l => D l n) atTop (𝓝 (C n))) (d s r j : ℕ) :
    Tendsto (fun l => partialSum d s (D l) r j) atTop (𝓝 (partialSum d s C r j)) := by
  induction j with
  | zero => exact tendsto_const_nhds
  | succ j ih => exact ih.add ((tendsto_dif h j (r+1)).const_mul _)

variable (μ : ℕ → Spectrum) (c : ℕ → ℝ)
    (hc : ∀ n : ℕ,Tendsto (fun l => moment (μ l) n) atTop (𝓝 (c n)))
theorem limit_sandwich {d s : ℕ} (hd : 0<d) (hs : s≤d) (r j : ℕ) :
    let C := stride d c
    partialSum d s C r j ≤ c (d*r+s) ∧
      c (d*r+s) ≤ partialSum d s C r j + wt d s j * dif C j r := by
  have h (n : ℕ) : Tendsto (fun l => stride d (moment (μ l)) n) atTop (𝓝 (stride d c n)) :=
    hc (d*n)
  have b := tendsto_sum h d s r j
  exact ⟨le_of_tendsto_of_tendsto' b (hc _) (fun l => (finite_sandwich (μ l) hd hs r j).1),
    le_of_tendsto_of_tendsto' (hc _) (b.add ((tendsto_dif h j r).const_mul _))
      (fun l => (finite_sandwich (μ l) hd hs r j).2)⟩

theorem limit_gap (d r j : ℕ) : 0 ≤ dif (stride d c) j r := by
  have h (n : ℕ) : Tendsto (fun l => stride d (moment (μ l)) n) atTop (𝓝 (stride d c n)) :=
    hc (d*n)
  exact ge_of_tendsto' (tendsto_dif h j r) (fun l => dif_nonneg _ _ _ _)

theorem limit_tail (d q k j r : ℕ) (hj : k*q ≤ j)
    (B : ℝ) (hu : ∀ᶠ l in atTop, invMoment (μ l) (d*q) ≤ B) :
    (k:ℝ)^q * dif (stride d c) j r ≤ B := by
  have h (n : ℕ) : Tendsto (fun l => stride d (moment (μ l)) n) atTop (𝓝 (stride d c n)) :=
    hc (d*n)
  apply le_of_tendsto ((tendsto_dif h j r).const_mul _)
  filter_upwards [hu] with l hl
  exact (finite_tail _ d q k j r hj).trans hl

#print axioms limit_sandwich
#print axioms limit_tail
end
end Recover176
