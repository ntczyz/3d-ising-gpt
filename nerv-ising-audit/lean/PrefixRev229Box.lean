import Plus
open Cubic Cubic.Plus Filter Topology Finset Real
noncomputable section
namespace Rev229

theorem weightPerturb {I : Type} [Fintype I] [Nonempty I] (w t f : I → ℝ)
    (pw : ∀ i, 0 < w i) (pf : ∀ i, |f i| ≤ 1)
    (c : ℝ) (ht : ∀ i, |t i| ≤ c) (h : ℝ) (hh : 0 < h) :
    (∑ i, f i * (w i * exp (h*t i))) / (∑ i, w i * exp (h*t i)) ≤
      (∑ i, f i * (w i * exp (0*t i))) / (∑ i, w i * exp (0*t i)) + 2*c*h := by
  let D (x : ℝ) (i : I) := w i * exp (x*t i)
  let A (x : ℝ) := ∑ i, f i * D x i
  let Z (x : ℝ) := ∑ i, D x i
  let Y (x : ℝ) := ∑ i, f i * (D x i*t i)
  let B (x : ℝ) := ∑ i, D x i*t i
  have pos (x : ℝ) (i : I) := show 0 < D x i from mul_pos (pw i) (exp_pos _)
  have zp (x : ℝ) : 0 < Z x := sum_pos (fun i _ => pos x i) univ_nonempty
  have d (x : ℝ) (i : I) : HasDerivAt (fun u => D u i) (D x i*t i) x := by
    simpa only [D,one_mul,←mul_assoc] using
      (((hasDerivAt_id' x).mul_const (t i)).exp.const_mul (w i))
  let G := fun x => A x / Z x - 2*c*x
  let V := fun x => (Y x*Z x-A x*B x) / Z x ^ 2 - 2*c
  have de (x : ℝ) : HasDerivAt G (V x) x := by
    have a : HasDerivAt A (Y x) x :=
      HasDerivAt.fun_sum (fun i _ => (d x i).const_mul (f i))
    have b : HasDerivAt Z (B x) x := HasDerivAt.fun_sum (fun i _ => d x i)
    have t := (a.div b (zp x).ne').sub ((hasDerivAt_id' x).const_mul (2*c))
    rw [mul_one] at t
    exact t
  have neg (x : ℝ) : V x ≤ 0 := by
    have a : |A x| ≤ Z x := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [abs_mul,abs_of_pos (pos x i)]
      exact mul_le_of_le_one_left (pos x i).le (pf i)
    have b : |B x| ≤ Z x*c := by
      unfold Z B
      rw [sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [abs_mul,abs_of_pos (pos x i)]
      exact mul_le_mul_of_nonneg_left (ht i) (pos x i).le
    have y : Y x ≤ Z x*c := by
      unfold Y Z
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      refine (le_abs_self _).trans ?_
      rw [abs_mul,abs_mul,abs_of_pos (pos x i)]
      exact (mul_le_of_le_one_left (mul_nonneg (pos x i).le (abs_nonneg _))
        (pf i)).trans (mul_le_mul_of_nonneg_left (ht i) (pos x i).le)
    have r := mul_le_mul a b (abs_nonneg _) (zp x).le
    rw [←abs_mul] at r
    unfold V
    rw [sub_nonpos,div_le_iff₀ (sq_pos_of_pos (zp x))]
    linarith only [neg_le_abs (A x*B x),r,mul_le_mul_of_nonneg_right y (zp x).le]
  have anti : AntitoneOn G (Set.Icc 0 h) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x _ => (de x).continuousAt.continuousWithinAt)
      (fun x _ => (de x).hasDerivWithinAt) (fun x _ => neg x)
  have y := anti ⟨le_rfl,hh.le⟩ ⟨hh.le,le_rfl⟩ hh.le
  change A h / Z h ≤ A 0 / Z 0 + 2*c*h
  dsimp [G] at y
  linarith only [y]

theorem centralTilt (r : ℕ) (K h : ℝ) (hh : 0 < h) :
    central K h r ≤ central K 0 r + 2*(2*(r:ℝ)+1)^3*h := by
  let w (τ : BoxConfig r) := weight K .plus τ
  have t (τ : BoxConfig r) : |boxTotal τ| ≤ (2*(r:ℝ)+1)^3 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have e (x : ↥(box r)) : |s (τ x)| = 1 := by
      cases τ x <;> simp [s]
    simp only [e,sum_const,card_univ,Fintype.card_coe,card_box,nsmul_eq_mul,mul_one]
    norm_cast
  exact weightPerturb w boxTotal (fun τ => s (τ (center r))) (fun _ => exp_pos _)
    (fun τ => by cases τ (center r) <;> simp [s]) _ t h hh

#print axioms weightPerturb
#print axioms centralTilt

end Rev229
