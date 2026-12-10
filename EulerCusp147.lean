import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace EulerCusp147
open Set

/-- An Euler derivative O(x) integrates to O(x) at a vanishing endpoint. -/
theorem descend {f g : ℝ → ℝ} {C : ℝ}
    (fc : ContinuousOn f (Icc 0 1)) (zero : f 0 = 0)
    (jet : ∀ x, 0 < x → x ≤ 1 → HasDerivAt f (g x/x) x)
    (bound : ∀ x, 0 < x → x ≤ 1 → |g x| ≤ C*x) :
    ∀ x, 0 < x → x ≤ 1 → |f x| ≤ C*x := by
  intro x pos one
  obtain ⟨u, hu, slope⟩ := exists_hasDerivAt_eq_slope f (fun y => g y/y) pos
    (fc.mono (Icc_subset_Icc_right one))
    (fun y hy => jet y hy.1 (hy.2.le.trans one))
  have est := (div_le_iff hu.1).mpr (bound u hu.1 (hu.2.le.trans one))
  rw [zero,sub_zero,sub_zero] at slope
  have eq := congrArg abs slope
  simp only [abs_div, abs_of_pos hu.1, abs_of_pos pos] at eq
  exact (div_le_iff pos).mp (eq ▸ est)

/-- After removing any finite multiplicity of the zero Euler root, an
unbounded primitive contradicts the remaining O(x) inhomogeneity. -/
theorem no_slow_primitive (v : ℕ → ℝ → ℝ) (m : ℕ) (C : ℝ) (cpos : 0 ≤ C)
    (cont : ∀ i, ContinuousOn (v (i+1)) (Icc 0 1))
    (zero : ∀ i, v (i+1) 0 = 0)
    (jet : ∀ i x, 0 < x → x ≤ 1 → HasDerivAt (v i) (v (i+1) x/x) x)
    (unbounded : ∀ M : ℝ, ∃ x, 0<x ∧ x≤1 ∧ M < |v 0 x|) :
    ¬ (∀ x, 0<x → x≤1 → |v (m+1) x| ≤ C*x) := by
  have lower (n : ℕ) :
      (∀ x, 0<x → x≤1 → |v (n+1) x| ≤ C*x) →
      (∀ x, 0<x → x≤1 → |v 1 x| ≤ C*x) := by
    induction n with
    | zero => exact id
    | succ k ih =>
      intro h
      exact ih (descend (cont k) (zero k) (jet (k+1)) h)
  intro top
  have base := lower m top
  obtain ⟨x, xpos, xone, hx⟩ := unbounded (|v 0 1|+C)
  rcases lt_or_eq_of_le xone with lt | rfl
  · have cc : ContinuousOn (v 0) (Icc x 1) := fun y hy =>
      (jet 0 y (xpos.trans_le hy.1) hy.2).continuousAt.continuousWithinAt
    obtain ⟨u, hu, slope⟩ := exists_hasDerivAt_eq_slope (v 0) (fun y => v 1 y/y)
      lt cc (fun y hy => jet 0 y (xpos.trans hy.1) hy.2.le)
    have up := xpos.trans hu.1
    have est := (div_le_iff up).mpr (base u up hu.2.le)
    have eq := congrArg abs slope
    simp only [abs_div,abs_of_pos up,abs_of_pos (sub_pos.mpr lt)] at eq
    have diff := (div_le_iff (sub_pos.mpr lt)).mp (eq ▸ est)
    have tri := abs_add (v 0 x-v 0 1) (v 0 1)
    rw [sub_add_cancel, abs_sub_comm] at tri
    nlinarith [mul_nonneg cpos xpos.le]
  · linarith

end EulerCusp147
#print axioms EulerCusp147.descend
#print axioms EulerCusp147.no_slow_primitive
