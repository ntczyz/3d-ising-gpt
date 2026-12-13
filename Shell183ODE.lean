import Shell183Gap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Exp

namespace Shell183
open Set Filter Real
open scoped Topology
noncomputable section

theorem decrease (f : ℝ → ℝ) {x y : ℝ} (h : x ≤ y)
    (d : ∀ z ∈ Icc x y, ∃ a, a ≤ 0 ∧ HasDerivAt f a z) : f y ≤ f x := by
  have d' : ∀ z ∈ Icc x y, DifferentiableAt ℝ f z :=
    fun z hz => (d z hz).choose_spec.2.differentiableAt
  have anti : AntitoneOn f (Icc x y) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun z hz => (d' z hz).continuousAt.continuousWithinAt)
      (fun z hz => (d' z (interior_subset hz)).differentiableWithinAt)
      (fun z hz => by
        obtain ⟨a,ha,hf⟩ := d z (interior_subset hz)
        rw [hf.deriv]
        exact ha)
  exact anti (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

theorem exp_deriv (x : ℝ) : HasDerivAt Real.exp (exp x) x := by
  have a : Tendsto Real.exp (𝓝[≠] (0:ℝ)) (𝓝 1) := by
    simpa using (Real.continuous_exp.continuousAt (x := (0:ℝ))).continuousWithinAt
      (s := ({0} : Set ℝ)ᶜ) |>.tendsto
  have b : Tendsto (fun t : ℝ => (exp t - 1) / t) (𝓝[≠] 0) (𝓝 1) := by
    have c : Tendsto (fun _ : ℝ => (1:ℝ)) (𝓝[≠] 0) (𝓝 1) := tendsto_const_nhds
    have l := c.min a
    have r := c.max a
    rw [min_self] at l
    rw [max_self] at r
    have both : ∀ᶠ t in 𝓝[≠] (0:ℝ), min 1 (exp t) ≤ (exp t-1)/t ∧
        (exp t-1)/t ≤ max 1 (exp t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have low := Real.add_one_le_exp t
      have high := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
      rw [← Real.exp_add, show -t + t = 0 by ring, Real.exp_zero] at high
      rcases lt_or_gt_of_ne (show t ≠ 0 from ht) with h|h
      · exact ⟨(min_le_right _ _).trans ((le_div_iff_of_neg h).mpr (by linarith)),
          ((div_le_iff_of_neg h).mpr (by linarith : 1*t ≤ exp t-1)).trans (le_max_left _ _)⟩
      · exact ⟨(min_le_left _ _).trans ((le_div_iff h).mpr (by linarith)),
          ((div_le_iff h).mpr (by linarith : exp t-1 ≤ exp t*t)).trans (le_max_right _ _)⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l r (both.mono fun _ h => h.1)
      (both.mono fun _ h => h.2)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have d := b.const_mul (exp x)
  rw [mul_one] at d
  apply d.congr'
  filter_upwards with t
  simp only [Real.exp_add, smul_eq_mul, div_eq_mul_inv]
  ring

theorem expD (M x : ℝ) :
    HasDerivAt (fun z : ℝ => M*exp (-z)) (-(M*exp (-x))) x := by
  simpa [Function.comp_def] using (((exp_deriv (-x)).comp x (hasDerivAt_id x).neg).const_mul M)

theorem expZ (M : ℝ) : Tendsto (fun x : ℝ => M*exp (-x)) atTop (𝓝 0) := by
  simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul M

theorem descend (k : ℕ) (H : ℕ → ℝ → ℝ) (M L : ℝ)
    (zH : ∀ j, Tendsto (H j) atTop (𝓝 0))
    (dH : ∀ j x, L ≤ x → HasDerivAt (H j) (-H (j+1) x) x)
    (h : ∀ x, L ≤ x → H k x ≤ M*exp (-x)) :
    ∀ x, L ≤ x → H 0 x ≤ M*exp (-x) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    apply ih
    intro x hx
    have z : Tendsto (fun t => M*exp (-t) - H k t) atTop (𝓝 0) := by
      simpa using (expZ M).sub (zH k)
    apply sub_nonneg.mp
    apply le_of_tendsto z
    filter_upwards [eventually_ge_atTop x] with y hy
    apply decrease _ hy
    intro t ht
    have gt := hx.trans ht.1
    exact ⟨_, by linarith [h t gt], (expD M t).sub (dH k t gt)⟩

/-- If v(x) ≥ c/x, J'(x)+v(x) cannot be exponentially small
when J tends to zero. Compare on [x, 2*x]. -/
theorem dyadic (J v : ℝ → ℝ) (c M L : ℝ) (hc : 0 < c)
    (zJ : Tendsto J atTop (𝓝 0))
    (low : ∀ x, L ≤ x → c ≤ x*v x)
    (d : ∀ x, L ≤ x → ∃ a, a + v x ≤ M*exp (-x) ∧ HasDerivAt J a x) :
    False := by
  let f := fun t => J t + M*exp (-t)
  have zf : Tendsto f atTop (𝓝 0) := by simpa [f] using zJ.add (expZ M)
  obtain ⟨x,hL,hx⟩ := ((eventually_ge_atTop L).and (eventually_gt_atTop (0:ℝ))).exists
  have zn := eventually_atTop.1 (zf.eventually (Ioo_mem_nhds
      (show -(c/8) < 0 by linarith) (show 0 < c/8 by linarith)))
  obtain ⟨N,hn⟩ := zn
  let u := max x N
  have up : 0 < u := hx.trans_le (le_max_left _ _)
  have a := hn u (le_max_right _ _)
  have b := hn (2*u) (le_trans (le_max_right x N) (by change u ≤ 2*u; linarith))
  let m := c/(2*u)
  have hm : m*(2*u) = c := by
    change c/(2*u)*(2*u) = c
    field_simp [up.ne']
  have step : f (2*u) + m*(2*u) ≤ f u + m*u := by
    apply decrease (fun s => f s + m*s) (show u ≤ 2*u by linarith)
    intro s hs
    have ge := (hL.trans (le_max_left x N)).trans hs.1
    obtain ⟨r,hr,dr⟩ := d s ge
    have l := low s ge
    have hms := mul_le_mul_of_nonneg_left hs.2 (show 0 ≤ m from div_nonneg hc.le (mul_pos (by norm_num) up).le)
    have hv : m ≤ v s := by
      apply le_of_mul_le_mul_left _ (up.trans_le hs.1)
      linarith
    refine ⟨_, ?_, (dr.add (expD M s)).add ((hasDerivAt_id s).const_mul m)⟩
    linarith
  have mm : m*u = c/2 := by linarith only [hm]
  rw [hm,mm] at step
  linarith only [hc,a.2,b.1,step]

end
#print axioms decrease
#print axioms exp_deriv
#print axioms expD
#print axioms expZ
#print axioms descend
#print axioms dyadic
end Shell183
