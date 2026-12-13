import Scale177Rate

namespace Scale177
open InverseLimit148 Filter
noncomputable section

theorem nonneg (F : Data) (j : ℕ) : 0 ≤ F.c j := by
  apply ge_of_tendsto' (F.hc j)
  intro l
  exact Finset.sum_nonneg (fun i h =>
    mul_nonneg ((F.spec l).nonneg i h) (pow_pos ((F.spec l).pos i h) j).le)

theorem positive_inverse (T : Data) (p : 0<T.c 0) (n : ℕ) : 0 < T.b n := by
  refine p.trans_le (le_of_tendsto_of_tendsto' (T.hc 0) (T.hb n) ?_)
  intro l
  have w := inv_monotone (T.spec l) (Nat.zero_le n)
  simpa only [invMoment,moment,pow_zero] using w

/-- Excludes a change of uniform temperature for the decimated covariance,
even if the proportionality is only asserted beyond an arbitrary finite cutoff.
The comparison inputs are inequalities, not an assumed decimation rule. -/
theorem no_temperature (F T : Data) (x y : ℝ)
    (p : 0<x) (u : x<1) (p' : 0<y) (u' : y<1)
    (fx : rates F x) (ty : rates T y)
    (f0 : 0<F.c 0) (t0 : 0<T.c 0)
    (base : lower x ≤ F.c 1/F.c 0)
    (warm : T.c 1/T.c 0 ≤ 144*(temp y)^2)
    (frigid : y ≤ 1/128 → cold_data y (T.c 1/T.c 0))
    (d : ℕ) (hd : 2≤d) (A : ℝ) (N : ℕ) :
    ¬ ∀ j ≥ N, F.c (d*j) = A*T.c j := by
  intro eq
  let ρ := F.c 1/F.c 0
  let σ := T.c 1/T.c 0
  have h : 0<1-x^2 := by nlinarith
  have g : 0<1-y^2 := by nlinarith
  have px : 0<U x := mul_pos (by positivity) h
  have py : 0<L y := div_pos (mul_pos (by positivity) g) (by positivity)
  have pos : 0<ρ := lt_of_lt_of_le (by unfold lower;positivity) base
  have first : F.c 1=ρ*F.c 0 := (div_mul_cancel₀ _ f0.ne').symm
  have pa : 0<A := by
    have big : 2≤d*(N+1) := by rw [Nat.mul_succ];exact hd.trans (Nat.le_add_left _ _)
    have z := (mul_pos (pow_pos pos _) f0).trans_le (jensen F ρ pos.le first _ big)
    rw [eq (N+1) (by omega)] at z
    exact pos_of_mul_pos_left z (nonneg T _)
  obtain ⟨c,b⟩ := all_moments F T d pa N eq
  have hrate := compare_rates F T x y px py fx ty (positive_inverse T t0) d hd pa b
  have small : σ < ρ^d := mismatch p u p' u' base warm frigid d hd hrate
  have d0 : F.c 0=A*T.c 0 := by simpa only [mul_zero] using c 0
  have d1 : F.c d=σ*F.c 0 := by
    rw [d0,show F.c d=A*T.c 1 by simpa only [mul_one] using c 1,mul_left_comm σ A]
    exact congrArg (fun z => A*z) (div_mul_cancel₀ _ t0.ne').symm
  have lowerD := jensen F ρ pos.le first d hd
  exact (not_lt_of_ge lowerD) (d1.trans_lt (mul_lt_mul_of_pos_right small f0))

#print axioms no_temperature
end
end Scale177
