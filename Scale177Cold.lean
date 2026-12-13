import Scale177Base
namespace Scale177
noncomputable section
theorem tiny {x u : ℝ} (p : 0<x) (a : x ≤ 1/2) (h : L x ≤ u)
    (small : u ≤ (1/4:ℝ)^8) : x ≤ 1/128 := by
  nlinarith [cold p a h]

theorem tail_small {x : ℝ} (p : 0<x) (a : x ≤ 1/128) : tail x ≤ 64*x^10 := by
  have h : 1/2 ≤ 1-3*x := by linarith
  have pos : 0 < 1-3*x := by linarith
  have g : 3^11*x^12/(1-3*x) ≤ 2*3^11*x^12 := by
    rw [div_le_iff pos]
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 3^11*x^12 by positivity)]
  have j : 3^5*x^6/(1-3*x) ≤ 2*3^5*x^6 := by
    rw [div_le_iff pos]
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 3^5*x^6 by positivity)]
  have t := pow_le_pow_left (by positivity) j 2
  have b := mul_le_mul_of_nonneg_right (pow_le_pow_left p.le a 2) (pow_pos p 10).le
  unfold tail
  linarith only [g,t,b,pow_pos p 10]

theorem defect_variance {x b : ℝ} (p : 0<x) (a : x≤1) (b0 : b ≤ 1/2)
    (bl : x^6/(1+x^6) ≤ b) : x^6/4 ≤ b*(1-b) := by
  have e : x^6 ≤ 1 := pow_le_one 6 p.le a
  have f : x^6/2 ≤ b := by
    apply le_trans _ bl
    apply div_le_div_of_nonneg_left (pow_pos p _).le (by positivity)
    linarith
  nlinarith [mul_le_mul_of_nonneg_left b0 (by linarith [pow_pos p 6] : 0 ≤ b)]

theorem cold_upper {x b z u ρ : ℝ} (p : 0<x) (a : x≤1/2) (h : L x ≤ u)
    (small : u ≤ (1/4:ℝ)^8) (b0 : b ≤ 1/2) (bl : x^6/(1+x^6) ≤ b)
    (joint : z ≤ tail x) (hr : ρ*(b*(1-b))=z-b^2) :
    ρ ≤ 1024*u^2 := by
  have v := defect_variance p (by linarith) b0 bl
  have pos := lt_of_lt_of_le (by positivity : 0 < x^6/4) v
  have j := joint.trans (tail_small p (tiny p a h small))
  have f : ρ ≤ 256*x^4 := by
    apply le_of_mul_le_mul_right _ pos
    have w := mul_le_mul_of_nonneg_left v (show 0≤256*x^4 by positivity)
    linarith only [hr,j,sq_nonneg b,w]
  exact f.trans (by nlinarith only [pow_le_pow_left (sq_nonneg x) (cold p a h) 2])

#print axioms tail_small
#print axioms defect_variance
#print axioms cold_upper
end
end Scale177
