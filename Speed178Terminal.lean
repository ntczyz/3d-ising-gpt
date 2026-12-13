import Speed178Map
namespace Speed178
noncomputable section

/-- Flip a single terminal with at most 6 incident bonds. -/
theorem flip_terminal {t y : ℝ} (p : 0<t) (h : t≤1/4)
    (q : 0<y) (flip : ((1-t)/(1+t))^6*(1+y) ≤ 1-y) :
    y ≤ 15/16 := by
  have a : (3/5:ℝ) ≤ (1-t)/(1+t) := by
    rw [le_div_iff (by positivity)]
    linarith
  have l := mul_le_mul_of_nonneg_right (pow_le_pow_left (by norm_num) a 6)
    (by positivity : 0≤1+y)
  linarith

theorem no_cold {t y : ℝ} {b : ℕ} (p : 0<t) (h : t≤1/4)
    (k : y≤15/16) (hb : 8≤b) (e : overlap t y b) : y≤1/4 := by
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
  exact e.1.trans ((pow_le_pow_left (mul_nonneg p.le (sq_nonneg _))
    ((upper p h).trans h) b).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hb))

theorem short_terminal {t y : ℝ} {b l : ℕ} (p : 0<t) (h : t≤1/4)
    (hb : 8≤b) (small : l≤b) (path : t^l ≤ y)
    (flip : ((1-t)/(1+t))^6*(1+y) ≤ 1-y) : ¬ overlap t y b := by
  intro e
  have q := (pow_pos p l).trans_le path
  have k := no_cold p h (flip_terminal p h q flip) hb e
  exact not_le_of_gt (window p h q k (by omega) e).2
    ((pow_le_pow_of_le_one p.le (by linarith) small).trans path)

#print axioms flip_terminal
#print axioms no_cold
#print axioms short_terminal
end
end Speed178
