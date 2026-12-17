import Roots214
namespace Boundary214
open Finset Dirichlet202 Poisson202 Bridge202 Filter
open scoped Topology
noncomputable section

theorem circle_re (v : ℂ) (h : Complex.abs v<1) (n : ℕ) :
    (((1+v)/(1-v)-1)/2-v*A v n)*(1-v) = v^(n+1) := by
  have p : 1-v ≠ 0 := by
    intro b
    have t : v = 1 := (sub_eq_zero.mp b).symm
    simp [t] at h
  have u : A v n * (1-v) = 1-v^n := geom_sum_mul_neg v n
  rw [sub_mul,mul_assoc v,u,pow_succ]
  field_simp
  ring

theorem partialCircle (z : ℂ) (hu : Complex.abs z=1) (r : ℝ) (hr : 0<r) (hs : r<1)
    (n : ℕ) :
    |(P r (chord z)-1)/2-∑ j∈range n, r^(j+1)*(z^(j+1)).re|≤r^(n+1)/(1-r) := by
  let v := (r:ℂ)*z
  have a : Complex.abs v = r := by
    dsimp [v]
    rw [map_mul,Complex.abs_ofReal,abs_of_pos hr,hu,mul_one]
  have low : 1-r ≤ Complex.abs (1-v) := by
    have b := (le_abs_self _).trans (Complex.abs_re_le_abs (1-v))
    rw [Complex.sub_re,Complex.one_re] at b
    have c := (le_abs_self _).trans (Complex.abs_re_le_abs v)
    linarith
  let q : ℂ := ((1+v)/(1-v)-1)/((2:ℝ):ℂ)-v*A v n
  have f : q*(1-v)=v^(n+1) := by simpa [q] using circle_re v (by rwa [a]) n
  have t := congrArg Complex.abs f
  rw [map_mul,Complex.abs_pow,a] at t
  have k : |q.re|≤ r^(n+1)/(1-r) := by
    apply le_trans (Complex.abs_re_le_abs q)
    rw [le_div_iff (by linarith : 0 < 1-r)]
    exact (mul_le_mul_of_nonneg_left low (Complex.abs.nonneg q)).trans t.le
  dsimp only [q,v] at k
  rw [Complex.sub_re,Complex.div_ofReal_re,Complex.sub_re,Complex.one_re,
    poisson_re z hu r,real_part] at k
  exact k

theorem partialRoots (s : Roots) (u : ℕ → ℝ) (r : ℝ) (hr : 0<r) (hs : r<1)
    (n : ℕ) (m : s.Match u n) :
    |(1-s.field r)/2-∑ j∈range n,u (j+1)*r^(j+1)|≤r^(n+1)/(1-r) := by
  let d (i : Fin s.k) := (P r (chord (s.z i))-1)/2-
    ∑ j∈range n,r^(j+1)*(s.z i^(j+1)).re
  have bridge : (∑ j∈range n,u (j+1)*r^(j+1)) =
      -∑ i,s.w i*(∑ j∈range n,r^(j+1)*(s.z i^(j+1)).re) := by
    simp only [mul_sum]
    rw [sum_comm,←sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    rw [←m _ (by omega) (by have := mem_range.mp hj; omega),moment,sum_mul,←sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  have e : (1-s.field r)/2-(∑ j∈range n,u (j+1)*r^(j+1)) = -∑ i,s.w i*d i := by
    have y : (∑ i,s.w i*((P r (chord (s.z i))-1)/2)) = (s.field r-1)/2 := by
      simp only [←mul_div_assoc,mul_sub,mul_one,←sum_div,sum_sub_distrib,s.one,Roots.field]
    rw [bridge]
    simp only [d,mul_sub (s.w _) (_/2),sum_sub_distrib,y]
    ring
  rw [e,abs_neg]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ i,s.w i*(r^(n+1)/(1-r)) := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul,abs_of_nonneg (s.pos i hi)]
      exact mul_le_mul_of_nonneg_left (partialCircle _ (s.unit i hi) r hr hs n) (s.pos i hi)
    _ = _ := by rw [←sum_mul,s.one,one_mul]

theorem moment_unit (u : ℕ → ℝ) (M : ℝ → ℝ) (h : realises u M) (j : ℕ) :
    |u (j+1)|≤1 := by
  obtain ⟨s,e,_⟩ := h (j+1) (1/2) (by norm_num) (by norm_num) 1 (by norm_num)
  rw [←e _ (by omega) le_rfl,moment]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  apply le_trans _ s.one.le
  apply sum_le_sum
  intro i hi
  have w := Complex.abs_re_le_abs (s.z i^(j+1))
  rw [Complex.abs_pow,s.unit i hi,one_pow] at w
  rw [abs_mul,abs_neg,abs_of_nonneg (s.pos i hi)]
  exact mul_le_of_le_one_right (s.pos i hi) w

theorem cut (u : ℕ → ℝ) (M : ℝ → ℝ) (h : realises u M) (r : ℝ) (hr : 0<r) (hs : r<1)
    (n : ℕ) : |(1-M r)/2-∑ j∈range n,u (j+1)*r^(j+1)|≤r^(n+1)/(1-r) := by
  let S := ∑ j∈range n,u (j+1)*r^(j+1)
  let x := (1-M r)/2-S
  let b := r^(n+1)/(1-r)
  change |x| ≤ b
  by_contra! l
  obtain ⟨s,e,w⟩ := h n r hr hs (|x|-b) (by linarith)
  have p : |(1-s.field r)/2-S| ≤ b := partialRoots s u r hr hs n e
  have v : |x| ≤ b+(|x|-b)/2 := by
    apply abs_le.mpr
    have eq : x=(1-M r)/2-S := rfl
    constructor <;> linarith only [eq,abs_le.mp w,abs_le.mp p]
  linarith

theorem magAbsolute (u : ℕ → ℝ) (M : ℝ → ℝ) (h : realises u M) (r : ℝ)
    (hr : 0<r) (hs : r<1) :
    HasSum (fun n => u (n+1)*r^(n+1)) ((1-M r)/2) := by
  have a : Summable (fun n => u (n+1)*r^(n+1)) := by
    apply Summable.of_norm_bounded _ (hasSum_geometric_of_lt_one hr.le hs).summable
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hr.le (n+1))]
    exact (mul_le_of_le_one_left (pow_nonneg hr.le (n+1)) (moment_unit u M h n)).trans
      (pow_le_pow_of_le_one hr.le hs.le (by omega))
  obtain ⟨v,b⟩ := a
  have d := ((tendsto_const_nhds (x:=(1-M r)/2)).sub b.tendsto_sum_nat).abs
  have w : Tendsto (fun n : ℕ => r^(n+1)/(1-r)) atTop (𝓝 0) := by
    have f := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hs).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using f.div_const (1-r)
  have e := le_of_tendsto_of_tendsto' d w (cut u M h r hr hs)
  rwa [sub_eq_zero.mp (abs_nonpos_iff.mp e)]

#print axioms circle_re
#print axioms partialCircle
#print axioms partialRoots
#print axioms moment_unit
#print axioms cut
#print axioms magAbsolute
end
end Boundary214
