import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace PlanarSupports142

variable {A : Type*} [CommRing A]

/-- The determinant of the path with m transverse bonds after vertical elimination. -/
def strip (a b : A) : ℕ → A
  | 0 => 1
  | 1 => 1+b^2
  | n+2 => (1+a^2+b^2)*strip a b (n+1)-a^2*strip a b n

theorem characteristic_at_boundary (a b : A) :
    (1+b^2)^2-(1+a^2+b^2)*(1+b^2)+a^2 = -a^2*b^2 := by ring

/-- Cleared closed form. The hypotheses are the two root equations and both end values. -/
theorem strip_closed (a b x y c d k : A)
    (hx : x*x=(1+a^2+b^2)*x-a^2) (hy : y*y=(1+a^2+b^2)*y-a^2)
    (h₀ : k=c+d) (h₁ : k*(1+b^2)=c*x+d*y) (n : ℕ) :
    k*strip a b n = c*x^n+d*y^n := by
  refine Nat.twoStepInduction (P := fun j => k*strip a b j=c*x^j+d*y^j)
    ?_ ?_ (fun n hn hnext => ?_) n
  · simpa [strip] using h₀
  · simpa [strip] using h₁
  ·
    change k*((1+a^2+b^2)*strip a b (n+1)-a^2*strip a b n) = _
    calc
      _ = (1+a^2+b^2)*(k*strip a b (n+1))-a^2*(k*strip a b n) := by ring
      _ = c*x^n*((1+a^2+b^2)*x-a^2)+d*y^n*((1+a^2+b^2)*y-a^2) := by
        rw [hnext,hn]; simp only [pow_succ]; ring
      _ = _ := by rw [← hx,← hy]; simp only [pow_succ]; ring

/-- Determinant ratio in the exact-support second difference at all lengths. -/
theorem path_support (d r : A) (n : ℕ) :
    (1+d*r^(n+2))*(1+d*r^n)-(1+d*r^(n+1))^2 = d*r^n*(1-r)^2 := by
  simp only [pow_succ]; ring

/-- Cleared annular determinant with antiperiodic transverse modes. -/
theorem annular_factor (x q : A) (m : ℕ) :
    x^m+(x*q^2)^m+2*(x*q)^m = x^m*(1+q^m)^2 := by
  rw [mul_pow,mul_pow,← pow_mul, Nat.mul_comm 2 m,pow_mul]; ring

theorem path_generating_tail (y : A) :
    2*y*(1-y)-2*y*((1-2*y-y^2)*(1-2*y)) =
    y^2*(2*(3-3*y-2*y^2)) := by ring

theorem convergence_constants :
    (11/50 : ℚ)*(1+11/50)/(1-11/50)=671/1950 ∧
    (671/1950 : ℚ)<7/20 ∧ 0<(1-2*(7/20)-2*(7/20)^2-(7/20)^3 : ℚ) := by
  norm_num

#print axioms strip_closed
#print axioms path_support
#print axioms characteristic_at_boundary
#print axioms annular_factor
#print axioms path_generating_tail
#print axioms convergence_constants
end PlanarSupports142
