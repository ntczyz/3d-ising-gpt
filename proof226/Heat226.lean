import Quad223
set_option autoImplicit false
namespace Infra226

theorem ratio (M m h t : ℝ) (b : 0≤t) (u : t<1/5)
    (d : m≤h+5*t*m) (f : M≤h+6*t*m) : (1-5*t)*M≤(1+t)*h := by
  have a := mul_le_mul_of_nonneg_left d b
  have c := mul_le_mul_of_nonneg_left f (show 0≤1-5*t by linarith)
  linarith only [a,c]

theorem effectiveMass (h M t K : ℝ) (p : 0<M) (f : 0≤h)
    (j : 0≤t) (w : t≤K)
    (q : t<1/5 → (1-5*t)*M≤(1+t)*h) : 4*(1/5-K)≤h/M := by
  rcases le_or_gt (1/5) K with k|k
  · exact le_trans (by linarith only [k] : 4*(1/5-K)≤0) (div_nonneg f p.le)
  have g := w.trans_lt k
  have a : 4*(1/5-K)*(1+t)≤1-5*t := by
    have y := mul_le_mul_of_nonneg_right (show 1/5-K≤1/5-t by linarith only [w])
      (show 0≤1+t by linarith only [j])
    linarith only [y,mul_nonneg (show 0≤1/5-t by linarith only [g])
      (show 0≤1-4*t by linarith only [g])]
  rw [le_div_iff p]
  apply (mul_le_mul_left (show 0<1+t by linarith only [j])).mp
  linarith only [q g, mul_le_mul_of_nonneg_right a p.le]

theorem term (K a p : ℝ) (h : 0≤a) (b : 0≤p) (d : p≤4) (e : 4*(1/5-K)≤a) :
    p/5≤K*p+a := by
  linarith only [mul_le_mul_of_nonneg_right e b, mul_le_mul_of_nonneg_left d h]

theorem capMass (q c K a : ℝ) (x : 0<q) (b : q≤4) (p : 0≤c)
    (m : 0≤a) (t : 4*(1/5-K)≤a) (h : c*(K*q+a)≤1) : c≤5/q := by
  rw [le_div_iff x]
  linarith only [h,mul_le_mul_of_nonneg_left (term K a q m x.le b t) p]

#print axioms ratio
#print axioms effectiveMass
#print axioms term
#print axioms capMass
end Infra226
