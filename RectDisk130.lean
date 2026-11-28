import RectMark130
import BudgetLink130

namespace RectGas130
open scoped BigOperators
noncomputable section
variable {F : Type}

theorem budget [NormedField F] (X Y Z : Nat) (w : Bond → F) (hw : ∀ e,‖w e‖≤(1/70:ℝ)) :
    DiskGas130.Budget (grid X Y Z) w (26/25) :=
  BudgetLink130.budget (grid X Y Z) w (boundary X Y Z)
    (fun _ _ _ => boundary_iff) (boundary12 X Y Z) hw

section Algebra
variable [CommRing F]

def spinWt (X Y Z : Nat) (w : Bond → F) (s : vertices X Y Z → Bool) :=
  ∏ e∈occupied X Y Z (extend s),w e

def observable (X Y Z : Nat) (w : Bond → F) (a : Bond) (s : vertices X Y Z → Bool) :=
  spinSign (ends (extend s) a).1 * spinSign (ends (extend s) a).2 * spinWt X Y Z w s

theorem observable_eq {X Y Z : Nat} (w : Bond → F) {a : Bond} (ha : a∈sites X Y Z)
    (s : vertices X Y Z → Bool) :
    observable X Y Z w a s=marked w a (occupied X Y Z (extend s)) := by
  unfold observable marked
  rw [←endpoints X Y Z (extend s) a ha]
  rfl

end Algebra
variable [NormedField F]

theorem fixed_disk (X Y Z : Nat) (w : Bond → F) (root : Bool) (a : Bond)
    (hw : ∀ e,‖w e‖≤(1/70:ℝ)) (ha : a∈sites X Y Z) :
    let S := {s : vertices X Y Z → Bool // AllShell root s}
    (∑ s : S, spinWt X Y Z w s.val)≠0 ∧
      ‖1-(∑ s : S,observable X Y Z w a s.val)/(∑ s : S, spinWt X Y Z w s.val)‖≤2/25 := by
  dsimp only
  simp only [observable_eq w ha,spinWt,signed_shell,physical_shell]
  have b := budget X Y Z w hw
  exact ⟨DiskGas130.zero_free (grid X Y Z) w _ (by norm_num) b _,defect_from_budget _ _ _ w _ _ b⟩

theorem free_disk [CharZero F] (X Y Z : Nat) (w : Bond → F) (a : Bond)
    (hw : ∀ e,‖w e‖≤(1/70:ℝ)) (ha : a∈sites X Y Z) :
    (∑ s : vertices X Y Z → Bool, spinWt X Y Z w s)≠0 ∧
      ‖1-(∑ s : vertices X Y Z → Bool,observable X Y Z w a s)/
        (∑ s : vertices X Y Z → Bool, spinWt X Y Z w s)‖≤2/25 := by
  simp only [observable_eq w ha,spinWt,signed_free,physical]
  have b := budget X Y Z w hw
  have nz := DiskGas130.zero_free (grid X Y Z) w _ (by norm_num) b (sites X Y Z)
  exact ⟨mul_ne_zero (by norm_num) nz,by
    rw [mul_div_mul_left _ _ (by norm_num : (2:F)≠0)]
    exact defect_from_budget _ _ _ w _ _ b⟩

end
end RectGas130
