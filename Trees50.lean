import Poles49
namespace Trees50

-- In the height basis T(x^s)=A_s x-c_s x^(s+1).
theorem height_step {K : Type*} [Field K] (h g x u : K) (a : 1-g ≠ 0)
    (b : 1-h*g ≠ 0) :
    x*g*(1-u)/(1-g) + x*u*(h*g)/(1-h*g) =
    g/(1-g)*x - g*(1-h)/((1-g)*(1-h*g))*x*u := by
  field_simp [a,b]; ring

-- Rerooting flips the two component sizes at an edge: h^(m-s)=1/(h*h^s).
theorem cut_flip {K : Type*} [Field K] (h g : K) (hh : h ≠ 0) (hg : g ≠ 0)
    (a : 1-g ≠ 0) (b : 1-h*g ≠ 0) :
    (1/(h*g))*(1-h)/((1-1/(h*g))*(1-h*(1/(h*g)))) =
    g*(1-h)/((1-g)*(1-h*g)) := by
  have h1 : h*g-1 ≠ 0 := by intro e; apply b; linear_combination -e
  have h2 : g-1 ≠ 0 := by intro e; apply a; linear_combination -e
  have left : 1-1/(h*g)=(h*g-1)/(h*g) := by field_simp [hh,hg]
  have right : 1-h*(1/(h*g))=(g-1)/g := by field_simp [hh,hg]; ring
  rw [left,right,div_mul_div_comm,div_div_eq_mul_div]
  field_simp [hh,hg,h1,h2,a,b]; ring

-- Once one common phase is removed, every tree contributes a positive weight.
theorem aligned_sum {K : Type*} [Field K] [Algebra ℝ K] {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (phase : K) (hp : phase ≠ 0)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i) :
    (∑ i ∈ s, phase * algebraMap ℝ K (w i)) ≠ 0 := by
  rw [← Finset.mul_sum, ← map_sum]
  apply mul_ne_zero hp
  exact (map_ne_zero (algebraMap ℝ K)).mpr (ne_of_gt (Finset.sum_pos hw hs))

end Trees50

namespace Trees50
-- w=exp(i*pi/n), j=I, u=w^s. The three input identities are Euler's
-- sine factorization; the cancellation is valid in any field of char zero.
theorem edge_phase {K : Type*} [Field K] [CharZero K]
    (w u j a b c : K) (hw : w ≠ 0) (hu : u ≠ 0)
    (hj : j^2 = -1) (hb : b ≠ 0) (hc : c ≠ 0)
    (s0 : 1-w^2 = -2*j*w*a) (s1 : 1-u^2 = -2*j*u*b)
    (s2 : 1-w^2*u^2 = -2*j*(w*u)*c) :
    u^2*(1-w^2)/((1-u^2)*(1-w^2*u^2))=j*a/(2*b*c) := by
  have hJ : j ≠ 0 := by intro e; rw [e] at hj; norm_num at hj
  rw [s0,s1,s2]
  apply (div_eq_div_iff (by simp [hJ,hw,hu,hb,hc]) (by simp [hb,hc])).mpr
  linear_combination -4*j*w*u^2*a*b*c*hj
end Trees50
