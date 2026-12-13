import Corner180Fixed
namespace Corner180
open Real
noncomputable section

theorem small_exp {x : ℝ} (h : x≤cap) : exp x ≤ 1/1024 :=
  (Real.exp_le_exp.mpr h).trans_eq (Real.exp_log (by norm_num))

theorem exp_gap {x y : ℝ} (xy : x≤y) (h : y≤cap) :
    8*(exp y-exp x)≤(y-x)/128 := by
  have e := Real.add_one_le_exp (x-y)
  rw [Real.exp_sub,le_div_iff (Real.exp_pos _)] at e
  linarith only [e,mul_le_mul_of_nonneg_left (small_exp h) (sub_nonneg.mpr xy)]

/-- This bound uses a finite-volume log pressure slope bound,
and is independent of the existence of a derivative at the critical point. -/
theorem pressure_control (F : ℝ → ℝ) (origin : F 0=0)
    (mono : ∀ s t : ℝ, 0≤s → s≤t → t≤1/1024 → F s≤F t)
    (cost : ∀ s t : ℝ, 0≤s → s≤t → t≤1/1024 →
      F t-F s ≤ 3*((log (1+t)-log (1+s))+(log (1-s)-log (1-t)))) :
    Control (fun x => F (exp x)) := by
  have bound : ∀ s t : ℝ, 0≤s → s≤t → t≤1/1024 → F t-F s≤8*(t-s) := by
    intro s t ps le ht
    have pt := ps.trans le
    have t1 : 0<1-t := by linarith
    have s1 : 0<1-s := by linarith
    have l : log (1+t)-log (1+s) ≤ t-s := by
      rw [←Real.log_div (by positivity) (by positivity)]
      apply (Real.log_le_sub_one_of_pos (by positivity)).trans
      rw [sub_le_iff_le_add,div_le_iff (by positivity)]
      nlinarith
    have r : log (1-s)-log (1-t) ≤ 5/3*(t-s) := by
      rw [←Real.log_div s1.ne' t1.ne']
      apply (Real.log_le_sub_one_of_pos (div_pos s1 t1)).trans
      rw [sub_le_iff_le_add,div_le_iff t1]
      linarith only [mul_nonneg (sub_nonneg.mpr le) (show 0≤2-5*t by linarith)]
    linarith only [l,r,cost s t ps le ht]
  constructor
  · intro x hx
    have h := small_exp hx
    have p := (Real.exp_pos x).le
    have a := mono 0 _ le_rfl p h
    have b := bound 0 _ le_rfl p h
    exact ⟨origin ▸ a,by linarith⟩
  · intro x y le h
    exact mono _ _ (Real.exp_pos x).le (Real.exp_le_exp.mpr le) (small_exp h)
  · intro x y le h
    exact (bound _ _ (Real.exp_pos x).le (Real.exp_le_exp.mpr le)
      (small_exp h)).trans (exp_gap le h)

#print axioms exp_gap
#print axioms pressure_control
end
end Corner180
