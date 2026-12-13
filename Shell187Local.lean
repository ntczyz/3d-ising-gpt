import Shell187Gram

namespace Jet187
open Finset
open scoped BigOperators
noncomputable section

/-- Two copies of one transfer step, with the same central spin. -/
theorem double_face {I : Type*} [Fintype I] (A B G : I → ℝ) (s : ℝ) (h : s^2 = 1) :
    (∑ i, s * (A i * G i)) * (∑ j, s * (B j * G j)) =
    ∑ i, ∑ j, A i * B j * G i * G j := by
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_mul_mul_comm,← sq,h]
  ring

theorem row_prob (t : ℝ) :
    ((1+t^2)/2)^2 + 2*((1+t^2)/2)*((1-t^2)/2) + ((1-t^2)/2)^2 = 1 := by ring

theorem feedback (n : ℝ) :
    6*(n+1)*n/2-(n-1)-2 = 3*n^2+2*n-1 := by ring

theorem first_four :
    let f := fun n : ℤ => 3*n^2+2*n-1
    f 1=4 ∧ f (-1)=0 ∧ f (-2)=7 ∧ f (-3)+24=44 := by decide

theorem impossible (x a v : ℝ) (hx : 0 < x) (ha : x < a) (hv : v ≤ 1) :
    ¬ a ≤ x*v := by linarith [mul_le_of_le_one_right hx.le hv]

def eval8 (a : Fin 9 → ℝ) (x : ℝ) : ℝ :=
  a 0+a 1*x+a 2*x^2+a 3*x^3+a 4*x^4+a 5*x^5+a 6*x^6+a 7*x^7+a 8*x^8

/-- The h=4 contribution at n=0 must be included before interpolation. -/
theorem at_zero (a : Fin 9 → ℝ) (c : ℕ → ℝ)
    (known : ∀ n : ℕ, 1 ≤ n → n ≤ 9 → c n = eval8 a (n:ℝ))
    (leak : c 0 = eval8 a 0 + 24) :
    c 0 = 24 + 9*c 1 - 36*c 2 + 84*c 3 - 126*c 4 + 126*c 5 -
          84*c 6 + 36*c 7 - 9*c 8 + c 9 := by
  rw [leak,known 1 (by decide) (by decide),known 2 (by decide) (by decide),
    known 3 (by decide) (by decide),known 4 (by decide) (by decide),
    known 5 (by decide) (by decide),known 6 (by decide) (by decide),
    known 7 (by decide) (by decide),known 8 (by decide) (by decide),
    known 9 (by decide) (by decide)]
  unfold eval8
  push_cast
  ring

theorem z_simplify (t w : ℝ) :
    (1+t^2)*(1+t^2-2*t*w) = (1+t^2)*((1-w^2)+(w-t)^2) := by ring

theorem repair (B Z s : ℝ) (h : 1-s-B ≠ 0) :
    let d := (Z-B)/(1-s-B)
    (1-d)*B+d*(1-s)=Z := by dsimp; field_simp; ring

#print axioms double_face
#print axioms row_prob
#print axioms feedback
#print axioms first_four
#print axioms impossible
#print axioms at_zero
#print axioms z_simplify
#print axioms repair
end
end Jet187
