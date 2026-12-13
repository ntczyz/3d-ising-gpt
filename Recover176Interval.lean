import Recover176Bounds
namespace Recover176
open Set
noncomputable section

theorem ratio_le (f : ℝ → ℝ) {x : ℝ} (_hx : 0 < x) (hu : x ≤ 1)
    (h : ∀ y ∈ Icc x 1, ∃ t, 0 ≤ t ∧ HasDerivAt f t y) :
    f x ≤ f 1 := by
  have d : ∀ y ∈ Icc x 1, DifferentiableAt ℝ f y :=
    fun y hy => (h y hy).choose_spec.2.differentiableAt
  have mono : MonotoneOn f (Icc x 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y hy => (d y hy).continuousAt.continuousWithinAt)
      (fun y hy => (d y (interior_subset hy)).differentiableWithinAt)
      (fun y hy => by
        obtain ⟨t,ht,hf⟩ := h y (interior_subset hy)
        rw [hf.deriv]
        exact ht)
  exact mono (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu

theorem at_one (d s j : ℕ) :
    lo d s (j+1) 1 = 1 ∧ hi d s (j+1) 1 = 1 := by
  induction j with
  | zero => simp [hi,lo,gap,wt]
  | succ j ih =>
    have e : lo d s (j+1+1) 1 = 1 := by rw [lo];dsimp only;rw [ih.1];simp [gap]
    exact ⟨e,by rw [hi,e];simp [gap]⟩

theorem gap_nn {d s : ℕ} (hd : 0<d) (hs : s≤d) (j : ℕ)
    {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) : 0 ≤ gap d s j x :=
  mul_nonneg (wt_bound hd hs _).1 (pow_nonneg (sub_nonneg.mpr (pow_le_one _ hx.le hu)) _)

theorem pointwise {d s : ℕ} (hd : 0<d) (hs : s≤d) (j : ℕ)
    {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    lo d s j x ≤ x^s ∧ x^s ≤ hi d s j x := by
  cases j with
  | zero =>
    simp only [lo,hi,gap,wt,pow_zero,one_mul,zero_add]
    exact ⟨(pow_pos hx _).le,pow_le_one _ hx.le hu⟩
  | succ j =>
    constructor
    · have b := ratio_le (fun y => lo d s (j+1) y/y^s) hx hu (by
        intro y hy
        have yp := hx.trans_le hy.1
        have h1 : (s:ℝ) ≤ (d:ℝ)*(j+1) := (Nat.cast_le.mpr hs).trans
          (le_mul_of_one_le_right (Nat.cast_nonneg d) (le_add_of_nonneg_left (Nat.cast_nonneg j)))
        refine ⟨_,?_,ratio_deriv yp s (lo_deriv hd j y yp)⟩
        exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (pow_pos yp _).le)
          (gap_nn hd hs j yp hy.2)) (by positivity))
      dsimp only at b
      rw [(at_one d s j).1,one_pow,div_one,div_le_one (pow_pos hx _)] at b
      exact b
    · have b := ratio_le (fun y => -(hi d s (j+1) y/y^s)) hx hu (by
        intro y hy
        have yp := hx.trans_le hy.1
        have t := hi_deriv (s:=s) hd j y yp
        have e : (s:ℝ)*lo d s (j+1) y =
            (s:ℝ)*hi d s (j+1) y + -((s:ℝ)*gap d s (j+1) y) := by rw [hi];ring
        rw [e] at t
        refine ⟨_,?_,(ratio_deriv yp s t).neg⟩
        exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg s) (gap_nn hd hs _ yp hy.2))) (by positivity)))
      dsimp only at b
      rw [(at_one d s j).2,one_pow,div_one,neg_le_neg_iff,le_div_iff (pow_pos hx _),one_mul] at b
      exact b

#print axioms pointwise
end
end Recover176
