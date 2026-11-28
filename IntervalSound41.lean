import Perron41
namespace IntervalSound41
def within (v : ℝ) (a : Perron41.Box) := (a.l : ℝ) ≤ v ∧ v ≤ (a.u : ℝ)

theorem linear_hull (x l u k : ℝ) (hx : l≤x ∧ x≤u) :
    min (l*k) (u*k) ≤ x*k ∧ x*k ≤ max (l*k) (u*k) := by
  rcases le_total 0 k with h|h
  · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx.1 h),
            le_trans (mul_le_mul_of_nonneg_right hx.2 h) (le_max_right _ _)⟩
  · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx.2 h),
            le_trans (mul_le_mul_of_nonpos_right hx.1 h) (le_max_left _ _)⟩

theorem box_mul {a b : Perron41.Box} {x y : ℝ} (hx : within x a) (hy : within y b) :
    within (x*y) (a*b) := by
  obtain ⟨xl,xu⟩ := linear_hull x a.l a.u y hx
  obtain ⟨ll,lu⟩ := linear_hull y b.l b.u a.l hy
  obtain ⟨ul,uu⟩ := linear_hull y b.l b.u a.u hy
  rw [mul_comm y (a.l : ℝ),mul_comm (b.l : ℝ) (a.l : ℝ),mul_comm (b.u : ℝ) (a.l : ℝ)] at ll lu
  rw [mul_comm y (a.u : ℝ),mul_comm (b.l : ℝ) (a.u : ℝ),mul_comm (b.u : ℝ) (a.u : ℝ)] at ul uu
  unfold within
  change ((min (min (a.l*b.l) (a.l*b.u)) (min (a.u*b.l) (a.u*b.u)) : Int) : ℝ) ≤ _ ∧
    _ ≤ ((max (max (a.l*b.l) (a.l*b.u)) (max (a.u*b.l) (a.u*b.u)) : Int) : ℝ)
  push_cast
  exact ⟨(min_le_min ll ul).trans xl, xu.trans (max_le_max lu uu)⟩
end IntervalSound41
