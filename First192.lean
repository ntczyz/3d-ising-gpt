import Axis192

/-! The first order at which the 1D and 2D inputs alone fail.
Here k=6. Only a single square or one six-cycle can occur, since
a second loop starts at v^8. All identities are over exact scalars. -/
namespace First192
noncomputable section

/-- lambda=z(1-lambda)^2. The z^2 and z^3 coefficients use lambda_1=1. -/
theorem pair_series (a b : ℝ) (second : a= -2*1)
    (third : b= -2*a+1^2) :
    a= -2 ∧ b=5 ∧ 4*a= -8 ∧ 4*b+6*a^2+2=46 := by
  rw [second] at third
  rw [second,third]
  norm_num

/-- 4 and 6 are the degrees of the elementary cycles. -/
def first (k n : ℝ) := k*n*2
def second (k n : ℝ) := k*n*(-3)+(first k n)^2/2

/-- [p^5 v^6] divided by k in the Lagrange formula. -/
def low (n : ℝ) :=
  (n*(n-1)/2)*(4*second 6 n + (-8)*5*first 6 n + 46*6)
def complete (n : ℝ) := low n + (n*(n-1)*(n-2)/6)*16*6
def third (f : ℝ → ℝ) := f 3-3*f 2+3*f 1-f 0

theorem lower_general (n : ℝ) :
    low n=n*(n-1)/2*(288*n^2-552*n+276) := by
  unfold low second first
  ring

theorem planar : low 2=324 ∧ low 3=3636 := by
  norm_num [lower_general]
theorem missing : third low=2664 ∧ third complete=2760 ∧
    third complete-third low=96 := by
  norm_num [third,complete,lower_general]

/-- In the equality case k=2h the first missing term is 2h times
the rooted-cycle weight per site. -/
theorem every (h : ℕ) (n : ℝ) (h2 : 2≤h) (hn : 0<n) (b : ℝ) :
    b < b+(2*(h:ℝ))*n := by
  have hp : (0:ℝ)<h := by exact_mod_cast (show 0<h by omega)
  exact lt_add_of_pos_right b (mul_pos (mul_pos (by norm_num) hp) hn)

#print axioms pair_series
#print axioms lower_general
#print axioms planar
#print axioms missing
#print axioms every
end
end First192
