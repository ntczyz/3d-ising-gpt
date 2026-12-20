import AbfField

open Cubic ColumnEnergy Set
noncomputable section
namespace ABF
variable {N : ℕ} [NeZero N] {K L x h s a : ℝ}

def secN (N : ℕ) (K h a : ℝ) : ℝ :=
  (fieldPeriodicPressure K (h+a) N - fieldPeriodicPressure K h N) / a

def sec (K h a : ℝ) : ℝ := (fieldPressure K (h+a) - fieldPressure K h) / a

theorem lowM (N : ℕ) [NeZero N] (K h : ℝ) (ha : 0 < a) :
    torusMag N K h ≤ secN N K h a := by
  have ht := torusMag_tangent N K h (h+a)
  rw [secN,le_div_iff₀ ha]
  linarith only [ht]

theorem hiM (N : ℕ) [NeZero N] (K h : ℝ) (ha : 0 < a) :
    secN N K h a ≤ torusMag N K (h+a) := by
  have ht := torusMag_tangent N K (h+a) h
  rw [secN,div_le_iff₀ ha]
  linarith only [ht]

theorem rectangles (hN : 3 ≤ N) (hK : 0 < K) (hL : K ≤ L)
    (hs : 0 < s) (ha : 0 < a) (hah : s+a ≤ h) (hx : x ∈ Icc K L) :
    h / secN N L h a - (s+a) / secN N K s a ≤ R N x h - R N x s := by
  have px := hK.trans_le hx.1
  have ph := (add_pos hs ha).trans_le hah
  have q1 : torusMag N x h ≤ secN N L h a :=
    (mag_mono hN ph px (hK.trans_le hL) hx.2).trans (lowM N L h ha)
  have q2 : secN N K s a ≤ torusMag N x (s+a) :=
    (hiM N K s ha).trans (mag_mono hN (add_pos hs ha) hK px hx.1)
  have q3 := (mag_pos N hK.le hs).trans_le (lowM N K s ha)
  apply le_trans _ (finite_field hN px hs (le_add_of_nonneg_right ha.le) hah)
  exact sub_le_sub (div_le_div_of_nonneg_left ph.le (mag_pos N px.le ph) q1)
    (div_le_div_of_nonneg_left (add_pos hs ha).le q3 q2)

def product (N : ℕ) (h s x : ℝ) :=
  x * (fieldPeriodicPressure x h N - fieldPeriodicPressure x s N)

theorem dproduct (N : ℕ) [NeZero N] (h s x : ℝ) :
    HasDerivAt (product N h s) (R N x h - R N x s) x := by
  have hd := (hasDerivAt_id' x).mul ((dpressure_T N x h).fun_sub (dpressure_T N x s))
  rw [show R N x h - R N x s =
    1 * (fieldPeriodicPressure x h N - fieldPeriodicPressure x s N) +
      x * (dens N x h - dens N x s) by unfold R; ring]
  exact hd

theorem step_bound (f : ℝ → ℝ) (f' : ℝ → ℝ) (c : ℝ)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hL : K ≤ L)
    (hl : ∀ x ∈ Icc K L, c ≤ f' x) :
    (L-K) * c ≤ f L - f K := by
  let g (x : ℝ) := f x - x * c
  have hg (x : ℝ) : HasDerivAt g (f' x - c) x := by
    simpa only [one_mul] using! (hd x).fun_sub ((hasDerivAt_id' x).mul_const c)
  have hm : MonotoneOn g (Icc K L) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (hg x).continuousAt.continuousWithinAt)
      (fun x _ => (hg x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hg x).deriv]
    exact sub_nonneg.mpr (hl x (interior_subset hx))
  have hc := hm (left_mem_Icc.mpr hL) (right_mem_Icc.mpr hL) hL
  unfold g at hc
  linarith only [hc]

theorem finite_rectangle (hN : 3 ≤ N) (hK : 0 < K) (hL : K ≤ L)
    (hs : 0 < s) (ha : 0 < a) (hah : s+a ≤ h) :
    (L-K) * (h / secN N L h a - (s+a) / secN N K s a) ≤
      product N h s L - product N h s K :=
  step_bound (product N h s) (fun x => R N x h - R N x s) _
    (dproduct N h s) hL (fun _ => rectangles hN hK hL hs ha hah)

#print axioms rectangles
#print axioms finite_rectangle
end ABF
