import MirrorTrial37
namespace PositiveResidual37
open scoped BigOperators
-- Each positive eigenvalue is at most the Perron root. Squared overlaps are p.
theorem moment_bound {ι : Type*} [Fintype ι] (l p : ι → ℝ) (r : ℝ)
    (lo : ∀ i, 0≤l i) (hi : ∀ i,l i≤r) (hp : ∀ i,0≤p i) :
    (∑ i,p i*(l i)^2) ≤ r*∑ i,p i*l i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [mul_nonneg (mul_nonneg (hp i) (lo i)) (sub_nonneg.mpr (hi i))]
theorem residual {ι : Type*} [Fintype ι] (w g u : ι → ℝ) (a b : ℝ)
    (wpos : ∀ i, 0<w i)
    (cross : ∑ i, g i*u i=a*b) (norm : ∑ i, (u i)^2/(w i)=b) :
    (∑ i, (w i*g i-a*u i)^2/(w i))=
      (∑ i, w i*(g i)^2)-a*(a*b) := by
  have term (i : ι) : (w i*g i-a*u i)^2/(w i)=
      w i*(g i)^2-2*a*(g i*u i)+a^2*((u i)^2/(w i)) := by
    field_simp [(wpos i).ne']; ring
  simp_rw [term]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,cross,norm]
  ring
-- Removing a single ferromagnetic edge leaves nonnegative even- and pair-source
-- coefficients A,B. Reinsert the edge at its true weight t.
theorem bond (a b t : ℝ) (hb : 0≤b) (ht : 0≤t) (ho : t≤1) :
    t*(a+t*b) ≤ b+t*a := by
  nlinarith [mul_nonneg hb (mul_nonneg (sub_nonneg.mpr ho) (show 0≤1+t by linarith))]
theorem omitted (g v t : ℝ) (ht : 0<t) (hv : 0≤v) (h : t*v≤g) :
    t^4*v^2 ≤ (t^2*g)^2/t^2 := by
  have hh : (t*v)^2 ≤ g^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤g+t*v by nlinarith [mul_nonneg ht.le hv])]
  apply (le_div_iff (sq_pos_of_pos ht)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0≤t^4 by positivity)]
end PositiveResidual37

