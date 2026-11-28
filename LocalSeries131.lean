import ExactRadius131

namespace LocalSeries131
open CubicBranch130 JetDisk130 RectMono130 LexThermo130 LimitWall130
open scoped BigOperators
noncomputable section

theorem complex_error (l : ℕ) (w : ℂ) (hw : ‖w‖≤radius) :
    ‖complexSpin (dimX l) (dim l) (dim l) (mark l) w -
      (1-∑' k : ℕ,(coeff k:ℂ)*w^k)‖≤(4/25)*(70*‖w‖)^l := by
  have h := compare (by norm_num : 0<radius) (complex_budget (boxes l)) absolute_budget
    w hw l (fun k hk => congrArg (Int.cast (R:=ℂ)) (ExactRadius131.exact_row k l hk).symm)
  rw [complex_box w hw l] at h
  rw [←norm_neg]
  convert h using 1
  · congr 1; ring
  · unfold radius; ring

theorem real_error (l : ℕ) (w : ℝ) (hw : 0<w) (small : w<radius) :
    |localCorr w l-infiniteCorr w|≤(4/25)*(70*w)^l := by
  have h := compare (by norm_num : 0<radius) (budget (boxes l))
    (budget_limit (LexStable130.stable_map stable (Int.cast (R:=ℝ))) (fun m => budget (boxes m)))
    w (by rw [Real.norm_eq_abs,abs_of_pos hw]; exact small.le) l
    (fun k hk => congrArg (Int.cast (R:=ℝ)) (ExactRadius131.exact_row k l hk).symm)
  rw [real_box w (by rw [abs_of_pos hw]; exact small.le) l,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hw] at h
  rw [real_branch w hw small,←abs_neg]
  convert h using 1
  · congr 1; ring
  · unfold radius; ring
end
end LocalSeries131
