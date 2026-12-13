import Speed178Link
namespace Mixed179
open Speed178
noncomputable section
-- One-sided versions of the comparisons of round 178.
theorem cold_bound {t y : ℝ} {b : ℕ} (p : 0<t) (h : t≤1/4)
    (k : y≤15/16) (hb : 8≤b) (e : L y ≤ U t ^ b) : y≤1/4 := by
  by_contra! large
  have q : 0<y := by linarith
  have m := pow_le_pow_left q.le k 2
  have sy : 1-y^2 ≥ 1-(15/16:ℝ)^2 := by linarith
  have lo : (1/4:ℝ)^8 < L y := by
    rw [L,lt_div_iff (by positivity),U]
    have a := mul_le_mul large.le (pow_le_pow_left (by norm_num) sy 2)
      (sq_nonneg _) q.le
    have c := pow_le_pow_left (by positivity : 0≤1+3*y^2) (show 1+3*y^2≤4 by linarith) 2
    linarith only [a,c]
  apply not_le_of_gt lo
  exact e.trans ((pow_le_pow_left (mul_nonneg p.le (sq_nonneg _))
    ((upper p h).trans h) b).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hb))

theorem hot_bound {t y : ℝ} {b : ℕ} (p : 0<t) (h : t≤1/4)
    (q : 0<y) (k : y≤1/4) (hb : 3≤b) (e : L y ≤ U t ^ b) : y < t^b := by
  have u : 0 ≤ U t := mul_nonneg p.le (sq_nonneg _)
  have yy : y/2 ≤ t^3 := calc
    y/2 ≤ U t ^ b := (half q k).trans e
    _ ≤ t^b := pow_le_pow_left u (upper p h) b
    _ ≤ t^3 := pow_le_pow_of_le_one p.le (by linarith) hb
  have sy : y ≤ t/8 := by
    linarith only [yy,mul_le_mul_of_nonneg_left (pow_le_pow_left p.le h 2) p.le]
  have d : 1-t^2 < 1-8*y^2 := by nlinarith [pow_le_pow_left q.le sy 2]
  have z : 0 < 1-t^2 := by nlinarith [pow_le_pow_left p.le h 2]
  have m : (1-t^2)^(2*b) ≤ 1-t^2 := by
    simpa using pow_le_pow_of_le_one z.le (sub_le_self 1 (sq_nonneg t))
      (show 1≤2*b by omega)
  apply lt_of_mul_lt_mul_right _ z.le
  calc
    y*(1-t^2) < y*(1-8*y^2) := mul_lt_mul_of_pos_left d q
    _ ≤ U t ^ b := (lower q).trans e
    _ = t^b*(1-t^2)^(2*b) := by rw [U,mul_pow,pow_mul]
    _ ≤ t^b*(1-t^2) := mul_le_mul_of_nonneg_left m (pow_nonneg p.le _)


theorem gap {t y : ℝ} {m l : ℕ} (p : 0<t) (h : t≤1/4)
    (hm : 8≤m) (small : l≤m) (path : t^l ≤ y)
    (flip : ((1-t)/(1+t))^6*(1+y) ≤ 1-y) : (U t)^m < L y := by
  by_contra! e
  have q := (pow_pos p l).trans_le path
  have k := cold_bound p h (flip_terminal p h q flip) hm e
  exact not_le_of_gt (hot_bound p h q k (by omega) e)
    ((pow_le_pow_of_le_one p.le (by linarith) small).trans path)

#print axioms gap
end
end Mixed179
