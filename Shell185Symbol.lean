import Shell185Local
namespace Shell185
section
variable {R : Type} [CommRing R]

def vac (z : R) : R := 2*z^2-10*z
def arm1 (z : R) : R := z-5
def arm2 (z : R) : R := 2*z^2-15*z+13
def single (z : R) := z*(5*z^2-40*z+51)
def joint (z : R) := -8*z^2

/-- Four-step vacuum paths: down-down-up-up and down-up-down-up. -/
theorem paths (z : R) :
    (z^2-3*z-6) + ((z-3)^2-6-(z-3)) = vac z := by unfold vac; ring

/-- Extract the one-spin part. A common successor has been counted twice. -/
theorem single_arm (a z : R) :
    -2*a+(z-3)*a = a*arm1 z ∧
    6*a - 2*(z-3)*a + vac z*a - (3*(z-3)*a+8*a) = a*arm2 z := by
  unfold arm1 arm2 vac
  constructor <;> ring

theorem triple (a b c : R) :
    -2*((a+b+c)+(a+b+c)) = -4*(a+b+c) := by ring

theorem tensor (z : R) :
    z*(2*arm2 z+(arm1 z)^2) = single z ∧
    (-4)*z^2+(-4)*z^2 = joint z := by
  unfold arm1 arm2 single joint
  constructor <;> ring

/-- The alternative even-graph decomposition redistributes one end term. -/
theorem gauge (z : R) :
    single z + (-8)*z =
      z*(3*z^2-28*z+57) + 2*z*(z^2-6*z-7) := by unfold single; ring

/-- The normalized two-step block is -8*x^2. The term 8*x
in the one-step block is paired with it once per interior position. -/
theorem normalize (x : R) :
    2*x*arm1 (9*x)-8*x = 18*x*(x-1) ∧
    x*(5*(9*x)^2-40*(9*x)+51) - 8*(2*x*arm1 (9*x)) + (64-88)*x =
      x*(9*x-9)*(45*x-11)+8*x ∧
    joint (9*x) = 81*(-8*x^2) := by
  unfold arm1 joint
  refine ⟨?_,?_,?_⟩ <;> ring

theorem endpoint (n : ℕ) (x : R) :
    ((n:R)+2)*(8*x)*x^(n+1) + ((n:R)+1)*(-8*x^2)*x^n = 8*x^(n+2) := by
  rw [pow_succ x (n+1),pow_succ]
  ring

theorem row_mass (c : R) :
    (5*9^2-40*9+51) - 8*(2*(9-5)) + (64-c) - 8 = 88-c := by ring
end
theorem unique_bulk (c : ℝ)
    (mass : (5*9^2-40*9+51) - 8*(2*(9-5)) + (64-c) - 8 = 0) :
    c = 88 := by
  rw [row_mass] at mass
  linarith

#print axioms paths
#print axioms single_arm
#print axioms triple
#print axioms tensor
#print axioms gauge
#print axioms normalize
#print axioms endpoint
#print axioms row_mass
#print axioms unique_bulk
end Shell185
