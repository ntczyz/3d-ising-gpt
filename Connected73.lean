import Span72
namespace Connected73
open scoped BigOperators

def subPair (a b da db : ℝ) := a*b+a*db+da*b
theorem product_rule (a b da db k dk : ℝ) :
    (a*b+k)+(da*b+a*db+dk) = subPair a b da db + (k+dk) := by
  unfold subPair; ring
theorem quartet (l a b c : ℝ) :
    (l+a+b+c)^2-a^2-b^2-c^2 = l^2+2*l*(a+b+c)+2*(a*b+a*c+b*c) := by ring

theorem subtraction {ι : Type*} [Fintype ι] (v d : ι → ℝ) :
    (∑ i, ∑ j, (subPair (v i) (v j) (d i) (d j))^2) =
      (∑ i, (v i)^2)^2 + 4*(∑ i, (v i)^2)*(∑ i, v i*d i) +
      2*(∑ i, (v i)^2)*(∑ i, (d i)^2)+2*(∑ i, v i*d i)^2 := by
  have sep (f g : ι → ℝ) :
      (∑ i, ∑ j, f i*g j) = (∑ i, f i)*(∑ j, g j) := by
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_mul]
  have point (i j : ι) : (subPair (v i) (v j) (d i) (d j))^2 =
      (v i)^2*(v j)^2 + (v i)^2*(d j)^2 + (d i)^2*(v j)^2 +
      (v i)^2*(v j*d j) + (v i)^2*(v j*d j) +
      (v i*d i)*(v j)^2 + (v i*d i)*(v j)^2 +
      (v i*d i)*(v j*d j) + (v i*d i)*(v j*d j) := by unfold subPair; ring
  simp_rw [point]
  simp only [Finset.sum_add_distrib]
  simp only [sep]
  ring

-- From covariance of the four monotone combinations to a signed moment bound.
theorem split_cov (fg FG fG Fg : ℝ)
    (a : 0 ≤ FG+fG-Fg-fg) (b : 0 ≤ FG-fG+Fg-fg)
    (c : 0 ≤ FG+fG+Fg+fg) (d : 0 ≤ FG-fG-Fg+fg) : |fg| ≤ FG := by
  rw [abs_le]; constructor <;> linarith

theorem numerical_margin :
    (1/18 : ℚ)*((1+(5/23)*(21/20))/(1-3*(5/23)*(21/20)))^2 < 1 ∧
    ((5/23 : ℚ)^2)/(1/18) = 450/529 := by norm_num

-- Weighted row estimate after applying the distance triangle inequality.
theorem three_kernels {ι : Type*} [Fintype ι]
    (c f : ι → ι → ℝ) (hc : ∀ i j, 0 ≤ c i j) (hf : ∀ i j, 0 ≤ f i j)
    (A Y : ℝ) (hA : 0 ≤ A) (hY : 0 ≤ Y)
    (cr : ∀ i, ∑ j, c i j ≤ A) (fr : ∀ i, ∑ j, f i j ≤ Y) (i : ι) :
    (∑ k, c i k*(∑ l, f k l*(∑ j, c l j))) ≤ A*(Y*A) := by
  apply Span72.row_dom (c i) _ (Y*A) A (hc i) _ (mul_nonneg hY hA) (cr i)
  intro k
  exact Span72.row_dom (f k) _ A Y (hf k) cr hA (fr k)

end Connected73
