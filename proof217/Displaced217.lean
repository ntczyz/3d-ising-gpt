import Modulus201
set_option autoImplicit false
namespace Squeeze217
open Filter
open scoped Topology
noncomputable section

theorem displaced (K R V m f g : ℝ) (C T : ℕ→ℝ) (r : 1≤R) (k : 1/6≤K)
    (lo : f≤3/4*R^5) (hi : g≤1/4*R^5)
    (c : Tendsto C atTop (𝓝 (R^6*m^2))) (t : Tendsto T atTop (𝓝 0))
    (p : ∀ᶠ n in atTop, K*(2*R^6*V-2*C n)≤2*(f+g)-2*T n) :
    V-6/R≤m^2 := by
  have h : K*(2*R^6*V-2*(R^6*m^2)) ≤ 2*(f+g)-2*0 :=
    le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub (c.const_mul 2)).const_mul K)
      (tendsto_const_nhds.sub (t.const_mul 2)) p
  have j := Modulus201.fourier_split _ _ _ lo hi
  have u : 0<R := by linarith
  by_contra z
  have a : 6/R<V-m^2 := by linarith
  have b := (div_lt_iff u).mp a
  have d := mul_lt_mul_of_pos_right b (pow_pos u 5)
  have w : 0 < R^5 := by positivity
  have y : 0 ≤ 2*R^6*V-2*(R^6*m^2) := by linarith only [d,w]
  linarith only [j,h,d,mul_le_mul_of_nonneg_right k y]

theorem allK (R V V₀ m : ℝ) (h : V≤V₀) (q : V₀-6/R≤0) :
    V-6/R≤m^2 := by linarith [sq_nonneg m]

theorem lowerBlock (m v b R : ℝ) (j : b≤v) (c : v-6/R≤m^2) :
    max 0 (b-6/R)≤m^2 := max_le (sq_nonneg _) (by linarith)

theorem upperSqueeze (U L M : ℕ→ℝ) (m : ℝ) (A : ℕ→ℕ→ℝ)
    (h : Tendsto U atTop (𝓝 (m^2)))
    (v : ∀r,0<r→Tendsto (A r) atTop (𝓝 (M r))) (g : ∀r,0<r→m^2≤M r)
    (d : ∀ r n, 0<r → r≤n → A r n-6/(r:ℝ)≤L n)
    (ε:ℝ) (e:0<ε) : ∀ᶠ n in atTop,U n-L n<ε := by
  obtain ⟨r,hR⟩ := exists_nat_gt (18/ε)
  have s : (0:ℝ)<r := lt_trans (by positivity) hR
  have a : 0<r := by exact_mod_cast s
  have x : 6/(r:ℝ)<ε/3 := (div_lt_iff s).mpr (by linarith only [(div_lt_iff e).mp hR])
  have b := h.eventually (gt_mem_nhds (show m^2<m^2+ε/3 by linarith))
  have c := (v r a).eventually (lt_mem_nhds (show M r-ε/3<M r by linarith))
  filter_upwards [eventually_ge_atTop r,b,c] with n hn i j
  change U n<m^2+ε/3 at i
  change M r-ε/3<A r n at j
  linarith only [x,i,j,g r a,d r n a hn]

#print axioms displaced
#print axioms allK
#print axioms lowerBlock
#print axioms upperSqueeze
end
end Squeeze217
