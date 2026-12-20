import AbfDeriv

open Cubic ColumnEnergy Set
noncomputable section
namespace ABF

variable {N : ℕ} [NeZero N] {K s h u : ℝ}

theorem mag_pos (N : ℕ) [NeZero N] (hK : 0 ≤ K) (hh : 0 < h) :
    0 < torusMag N K h := by
  have hz := fieldSpinSum_pos N K 0
  have hZ : fieldSpinSum N K 0 < fieldSpinSum N K h := by
    have ha : 1 < (Real.cosh h)^(N^3) :=
      one_lt_pow₀ (Real.one_lt_cosh.mpr hh.ne') (pow_ne_zero _ (NeZero.ne N))
    exact lt_of_lt_of_le (lt_mul_of_one_lt_left hz ha) (fieldSpinSum_lower N hK h)
  have hp : fieldPeriodicPressure K 0 N < fieldPeriodicPressure K h N := by
    simp only [fieldPeriodicPressure,dif_neg (NeZero.ne N)]
    exact div_lt_div_of_pos_right (Real.log_lt_log hz hZ)
      (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))) 3)
  have ht := torusMag_tangent N K h 0
  by_contra! hn
  exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hh.le) hn))
    (ht.trans_lt (sub_neg.mpr hp))

def R (N : ℕ) [NeZero N] (K v : ℝ) :=
  fieldPeriodicPressure K v N + K * dens N K v

theorem dR (N : ℕ) [NeZero N] (K v : ℝ) :
    HasDerivAt (R N K)
      (torusMag N K v + K * deriv (fun x => torusMag N x v) K) v :=
  (dpressure_H N K v).fun_add ((maxwell N K v).const_mul K)

theorem dR_nn (hN : 3 ≤ N) (hK : 0 < K) (hh : 0 < h) :
    0 ≤ torusMag N K h + K * deriv (fun x => torusMag N x h) K := by
  have hm := mag_nn N K hh
  have hf := mag_force hN hK hh
  have hD := (mul_nonneg (mul_nonneg (by norm_num) (loss_pos K h).le) hm).trans hf
  exact add_nonneg hm (mul_nonneg hK.le hD)

theorem R_mono (hN : 3 ≤ N) (hK : 0 < K) : MonotoneOn (R N K) (Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi _)
    (fun x _ => (dR N K x).continuousAt.continuousWithinAt)
    (fun x _ => (dR N K x).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [(dR N K x).deriv]
  exact dR_nn hN hK (interior_subset hx)

theorem abf_at_m (hN : 3 ≤ N) (hK : 0 < K) (hh : 0 < h) :
    (torusMag N K h - h * deriv (torusMag N K) h) / (torusMag N K h)^2 ≤
      torusMag N K h + K * deriv (fun x => torusMag N x h) K := by
  rw [div_le_iff₀ (sq_pos_of_pos (mag_pos N hK.le hh))]
  linarith only [finite_strong_inequality N hN K h hK hh]

theorem finite_field (hN : 3 ≤ N) (hK : 0 < K)
    (hs : 0 < s) (hsu : s ≤ u) (huh : u ≤ h) :
    h / torusMag N K h - u / torusMag N K u ≤ R N K h - R N K s := by
  let g (x : ℝ) := R N K x - x / torusMag N K x
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt g
      (torusMag N K x + K * deriv (fun t => torusMag N t x) K -
        (torusMag N K x - x * deriv (torusMag N K) x) / (torusMag N K x)^2) x := by
    simpa only [one_mul] using! (dR N K x).fun_sub
      ((hasDerivAt_id' x).div (mag_field N K x).hasDerivAt (mag_pos N hK.le hx).ne')
  have hmono : MonotoneOn g (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hh : 0 < x := interior_subset hx
    rw [(hd x hh).deriv]
    exact sub_nonneg.mpr (abf_at_m hN hK hh)
  have hu := hs.trans_le hsu
  have a := hmono hu (hu.trans_le huh) huh
  have b := R_mono hN hK hs hu hsu
  unfold g at a
  linarith only [a,b]

#print axioms mag_pos
#print axioms R_mono
#print axioms finite_field
end ABF
