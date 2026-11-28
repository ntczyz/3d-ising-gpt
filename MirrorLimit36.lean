import MainRoot36
namespace MirrorLimit36
open Filter
open scoped Topology
-- a=1/H, b=1/W. The sign is +1 or -1 for the two eigenvalues.
noncomputable def rate (q sign a b : ℝ) :=
 (Real.log (1-q^2))/2 + (1-a/2-b/2+sign*a*b/2)*Real.log q
theorem log_rate (q sign : ℝ) (h w m k : ℕ) (hq : 0<q) (o : q<1)
    (ha : (0:ℝ)<h) (wb : (0:ℝ)<w)
    (half : (2:ℝ)*m=(h:ℝ)*w)
    (edge : (2:ℝ)*k=2*(h:ℝ)*w-h-w+sign) :
    Real.log ((1-q^2)^m*q^k)/((h:ℝ)*w)=rate q sign (1/h) (1/w) := by
  have nn : 0<1-q^2 := by nlinarith [mul_pos (sub_pos.mpr o) (by linarith : 0<1+q)]
  rw [Real.log_mul (pow_ne_zero _ nn.ne') (pow_ne_zero _ hq.ne'),Real.log_pow,Real.log_pow]
  unfold rate
  have hm : (m:ℝ)=(h:ℝ)*w/2 := by linarith
  have hk : (k:ℝ)=(2*(h:ℝ)*w-h-w+sign)/2 := by linarith
  rw [hm,hk]
  field_simp [ne_of_gt ha,ne_of_gt wb]
  ring
theorem limit_rate (q sign : ℝ) (a b : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => rate q sign (a n) (b n)) atTop (𝓝 (Real.log (1-q^2)/2+Real.log q)) := by
  have cont : Continuous (fun p : ℝ × ℝ => rate q sign p.1 p.2) := by
    unfold rate
    simp only [div_eq_mul_inv]
    fun_prop
  simpa [rate] using (cont.tendsto ((0,0) : ℝ × ℝ)).comp (ha.prod_mk_nhds hb)
theorem half_bound (q : ℝ) (h : 0<q) (s : q<1) :
    q*Real.sqrt (1-q^2)≤1/2 := by
  have hq : 0≤1-q^2 := by nlinarith [mul_pos (sub_pos.mpr s) (by linarith : 0<1+q)]
  have eq:= Real.sq_sqrt hq
  nlinarith [sq_nonneg (q-Real.sqrt (1-q^2))]
end MirrorLimit36

