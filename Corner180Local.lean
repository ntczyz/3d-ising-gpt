import Speed178Map
namespace Corner180
open Real Speed178
noncomputable section

theorem insert (t a b c : ℝ) :
    ((1+t*a)*(1+t*b)*(1+t*c)+(1-t*a)*(1-t*b)*(1-t*c))/2
    = 1+t^2*(a*b+a*c+b*c) := by ring

theorem peak {t : ℝ} (p : 0<t) (k : t<1) : U t ≤ 1/3 := by
  have aux : t*(1-t^2) ≤ 2/5 := by
    have z := mul_nonneg (sq_nonneg (t-29/50)) (show 0≤t+29/25 by linarith)
    linarith
  by_cases h : t≤1/3
  · have s : (1-t^2)^2 ≤ 1 := by nlinarith [pow_le_pow_left p.le k.le 2]
    exact (mul_le_of_le_one_right p.le s).trans h
  by_cases h2 : t≤5/12
  · have g : (1-t^2)^2 ≤ (8/9:ℝ)^2 :=
      pow_le_pow_left (by nlinarith) (by nlinarith) 2
    exact (mul_le_mul h2 g (sq_nonneg _) (by norm_num)).trans (by norm_num)
  rw [U,sq (1-t^2),←mul_assoc]
  exact (mul_le_mul aux (show 1-t^2≤5/6 by nlinarith) (by nlinarith)
    (by norm_num)).trans (by norm_num)

def cap : ℝ := log (1/1024)
def start (t C : ℝ) := log ((U t / C^2)^8)

theorem start_bound {t C : ℝ} (p : 0<t) (h : t<1) (hc : 1≤C) :
    start t C + 1/128 ≤ cap := by
  have u : 0<U t := mul_pos p (pow_pos (by nlinarith) _)
  have q : 0<U t/C^2 := div_pos u (by nlinarith)
  have small : U t/C^2 ≤ 1/3 :=
    (div_le_self u.le (by nlinarith)).trans (peak p h)
  have r := Real.log_le_sub_one_of_pos (div_pos (pow_pos q 8)
    (by norm_num : (0:ℝ)<1/1024))
  rw [Real.log_div (by positivity) (by norm_num)] at r
  unfold cap start
  linarith only [r, pow_le_pow_left q.le small 8]

theorem start_error {t D C e : ℝ} (p : 0<t) (h : t<1)
    (pd : 0<D) (pc : 0<C) (lo : log D≤log C) (hi : log C-log D≤e) :
    0≤start t D-start t C ∧ start t D-start t C≤16*e := by
  have u : 0<U t := mul_pos p (pow_pos (by nlinarith) _)
  unfold start
  rw [Real.log_pow,Real.log_pow,Real.log_div u.ne' (by positivity),
    Real.log_div u.ne' (by positivity),Real.log_pow,Real.log_pow]
  norm_num
  constructor <;> linarith

#print axioms insert
#print axioms peak
#print axioms start_bound
#print axioms start_error
end
end Corner180
