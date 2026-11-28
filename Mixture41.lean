import Exterior41
namespace Mixture41
theorem standardized_four (p q x y : ℝ) (h : p+q=1) (center : p*x+q*y=0)
    (variance : p*x^2+q*y^2=1) (a b c : ℝ) :
    p*(a+b*x+c*x^2)+q*(a+b*y+c*y^2)=a+c := by
  linear_combination a*h+b*center+c*variance
theorem binary_cubic (p q x y : ℝ) (mass : p+q=1) (center : p*x+q*y=0)
    (variance : p*x^2+q*y^2=1) :
    x*y = -1 ∧ p*x^3+q*y^3=x+y := by
  constructor
  · linear_combination -variance + (x+y)*center - (x*y)*mass
  · linear_combination (x+y)*variance - x*y*center
theorem fail_if_negative (u v c d : ℝ) (a : 0≤c+d*u) (b : 0≤c+d*v) :
    0≤c^2+c*d*(u+v)+d^2*(u*v) ∧ 0≤2*c+d*(u+v) := by
  constructor
  · convert mul_nonneg a b using 1 <;> ring
  · linarith [show c+d*u+(c+d*v)=2*c+d*(u+v) by ring]
end Mixture41
