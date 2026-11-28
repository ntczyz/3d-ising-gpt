import Seam96

namespace Purity96
open BigOperators

-- A positive two-spin amplitude of Frobenius norm one has a definite
-- loss of affinity against every normalized product amplitude.
theorem product_loss (a b c d u v x y : ℝ)
    (F : a^2+b^2+c^2+d^2=1) (U : u^2+v^2=1) (V : x^2+y^2=1) :
    (u*(a*x+b*y)+v*(c*x+d*y))^2 ≤ 1-(a*d-b*c)^2 := by
  let p := a*x+b*y
  let q := c*x+d*y
  let s := b*x-a*y
  let t := d*x-c*y
  have norm : p^2+q^2+(s^2+t^2)=1 := by
    dsimp [p,q,s,t]
    linear_combination (x^2+y^2)*F+V
  have det : p*t-q*s=a*d-b*c := by
    dsimp [p,q,s,t]
    linear_combination (a*d-b*c)*V
  have lag : (p*t-q*s)^2+(p*s+q*t)^2=(p^2+q^2)*(s^2+t^2) := by ring
  have st := add_nonneg (sq_nonneg s) (sq_nonneg t)
  have small : p^2+q^2≤1 := by rw [← norm]; exact le_add_of_nonneg_right st
  have prod : (p^2+q^2)*(s^2+t^2)≤s^2+t^2 := mul_le_of_le_one_left st small
  have uv : (u*p+v*q)^2+(u*q-v*p)^2=p^2+q^2 := by
    linear_combination (p^2+q^2)*U
  change (u*p+v*q)^2 ≤ _
  rw [det] at lag
  linarith only [uv,lag,prod,norm,sq_nonneg (u*q-v*p),sq_nonneg (p*s+q*t)]

-- Four-copy-product under the swap is the Gram-matrix purity numerator.
theorem swap {I J : Type*} [Fintype I] [Fintype J] (F : I → J → ℝ) (u v : I) :
    (∑ b, F u b*F v b)^2 =
      ∑ b, ∑ c, (F u b*F v c)*(F u c*F v b) := by
  rw [pow_two,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem affinity_step {I J : Type*} [Fintype I] [Fintype J]
    (w : I → ℝ) (f : I → J → ℝ) (α : ℝ) (hw : ∀ i, 0≤w i)
    (hf : ∀ i, ∑ j, f i j ≤ α) :
    (∑ i, ∑ j, w i*f i j) ≤ (∑ i, w i)*α := by
  simp_rw [← Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (hw i)
end Purity96
