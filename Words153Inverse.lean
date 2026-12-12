import Words153

/-! Inverse stability for the uniform auxiliary map. -/
noncomputable section
namespace Words153
variable {x y α z w : ℝ}

theorem inverse_step (xp : 0<x) (xy : x≤y) :
    (3/2:ℝ) * cap (g x)^2 * (y-x) ≤ cap x ^2 * (g y - g x) := by
  have dp := sub_nonneg.mpr xy
  rcases le_total x 2 with h | h
  · have cw : cap x = x := min_eq_left h
    have cg : cap (g x) = g x := min_eq_left (by
      unfold g
      nlinarith [mul_nonneg (sub_nonneg.mpr h) xp.le])
    rw [cw,cg,g,g]
    have p := mul_nonneg (sub_nonneg.mpr h) (show 0≤2+3*x by positivity)
    have r : 0≤x^2*(y-x)*((2-x)*(2+3*x)+8*(y-x)) :=
      mul_nonneg (by positivity) (add_nonneg p (by positivity))
    linarith only [r]
  · have cw : cap x = 2 := min_eq_right h
    have cg : cap (g x) = 2 := min_eq_right (by
      unfold g
      nlinarith [mul_nonneg (sub_nonneg.mpr h) xp.le])
    rw [cw,cg,g,g]
    linarith only [mul_nonneg dp (show 0≤x+y-4 by linarith)]

theorem slope (xp : 0<x) (xy : x≤y) (m : ℕ) :
    0<g^[m] x ∧ g^[m] x ≤ g^[m] y ∧
    (3/2:ℝ)^m * cap (g^[m] x)^2 * (y-x) ≤ cap x ^2 * (g^[m] y - g^[m] x) := by
  induction m with
  | zero => simpa using And.intro xp xy
  | succ m ih =>
    obtain ⟨p,h,b⟩ := ih
    have k := inverse_step p h
    have n : 0<cap (g^[m] x)^2 := pow_pos (lt_min p (by norm_num)) _
    simp only [Function.iterate_succ_apply']
    refine ⟨by unfold g; positivity, ?_, ?_⟩
    · change g^[m] x*(2+g^[m] x)/4 ≤ g^[m] y*(2+g^[m] y)/4
      linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤2+g^[m] x+g^[m] y by linarith)]
    · rw [pow_succ]
      apply le_of_mul_le_mul_right _ n
      have i := mul_le_mul_of_nonneg_right b
        (show 0≤(3/2:ℝ)*cap (g (g^[m] x))^2 by positivity)
      have j := mul_le_mul_of_nonneg_right k (sq_nonneg (cap x))
      linarith only [i,j]

theorem inverse_bound (xp : 0<x) (xy : x≤y) (m : ℕ) (large : 1≤g^[m] x) :
    (3/2:ℝ)^m * (y-x) ≤ 4*(g^[m] y-g^[m] x) := by
  obtain ⟨_,h,b⟩ := slope xp xy m
  have a : 1≤cap (g^[m] x) := le_min large (by norm_num)
  have c : 0<cap x := lt_min xp (by norm_num)
  have u : cap x≤2 := min_le_right _ _
  have i := mul_le_mul_of_nonneg_right (show 1≤cap (g^[m] x)^2 by nlinarith)
    (show 0≤(3/2:ℝ)^m*(y-x) from mul_nonneg (by positivity) (sub_nonneg.mpr xy))
  have j := mul_le_mul_of_nonneg_right (show cap x^2≤4 by nlinarith) (sub_nonneg.mpr h)
  linarith only [i,j,b]

theorem inverse_abs (xp : 0<x) (yp : 0<y) (m : ℕ)
    (large : 1≤g^[m] x) (largeb : 1≤g^[m] y) :
    (3/2:ℝ)^m * |y-x| ≤ 4 * |g^[m] y-g^[m] x| := by
  rcases le_total x y with xy|yx
  · rw [abs_of_nonneg (sub_nonneg.mpr xy),abs_of_nonneg
      (sub_nonneg.mpr (slope xp xy m).2.1)]
    exact inverse_bound xp xy m large
  · rw [abs_sub_comm,abs_sub_comm (g^[m] y),abs_of_nonneg (sub_nonneg.mpr yx),
      abs_of_nonneg (sub_nonneg.mpr (slope yp yx m).2.1)]
    exact inverse_bound yp yx m largeb

def extrapolate (z w : ℝ) := (4*z-2*w)/w^2

theorem scalar_pair (ap : 0<α) (zp : 0<z) (wp : 0<w) (m : ℕ)
    (hz : 1≤g^[m] (α*z)) (hw : 1≤g^[m+1] (α*w)) :
    (3/2:ℝ)^m * (α*w)^2 * |extrapolate z w / α - 1| ≤
    16 * |g^[m+1] (α*w) - g^[m] (α*z)| := by
  rw [Function.iterate_succ_apply] at hw ⊢
  have p : 0<g (α*w) := by unfold g; positivity
  have k := inverse_abs (mul_pos ap zp) p m hz hw
  have eq : (α*w)^2 * |extrapolate z w / α - 1| = 4 * |g (α*w)-α*z| := by
    have e : (α*w)^2 * (extrapolate z w / α - 1) = -4 * (g (α*w)-α*z) := by
      unfold extrapolate g
      field_simp
      ring
    have d := congrArg abs e
    rw [abs_mul,abs_of_nonneg (sq_nonneg (α*w)),abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<4)] at d
    exact d
  rw [mul_assoc,eq]
  linarith only [k]

#print axioms inverse_step
#print axioms slope
#print axioms inverse_abs
#print axioms scalar_pair
end Words153

