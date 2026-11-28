import Three91

namespace Chord92

-- Uniform notation for expectations of functions of the sign ab, with E[ab]=h.
def avg (h pos neg : ℚ) := ((1+h)*pos+(1-h)*neg)/2

theorem two_sign_cov (h a b c d : ℚ) :
    avg h ((a+b)*(c+d)) ((a-b)*(c-d)) -
    avg h (a+b) (a-b)*avg h (c+d) (c-d) = (1-h^2)*b*d := by
  unfold avg
  ring

theorem conditional_var (p q : ℚ) (a b : Bool) :
    let s : ℚ := if a then 1 else -1
    let t : ℚ := if b then 1 else -1
    (1+p*q*s*t)^2-(p*s+q*t)^2=(1-p^2)*(1-q^2) := by
  cases a <;> cases b <;> dsimp <;> ring

-- Rank-one change of statistical weight, at a missing direct edge:
-- the conditional expectation of (U-f)U times (V-g)V under independence.
theorem residual_pair (f g : ℚ) :
    avg f ((1-f)*1) (((-1)-f)*(-1)) *
      avg g ((1-g)*1) (((-1)-g)*(-1)) = (1-f^2)*(1-g^2) := by
  unfold avg
  ring

-- Difference between the end precision of a path closed with a direct
-- edge g and the inverse of its two-endpoint covariance. Denominators cleared.
theorem restore_arm (r g : ℚ) :
    (r+g)*(1+g*r)*(1-g*r) - g*(1+g*r)*(1-r^2)
      = r*(1+g*r)*(1-g^2) := by ring

theorem variance_ratio (x y h : ℚ) (hx : 1+x^2-2*x*h≠0) (hy : 1+y^2-2*y*h≠0) :
    let a := 1+x^2
    let b := 1+y^2
    1 - avg h ((a-2*x)*(b-2*y)) ((a+2*x)*(b+2*y))/
      ((a-2*x*h)*(b-2*y*h)) =
      -4*x*y*(1-h^2)/((a-2*x*h)*(b-2*y*h)) := by
  dsimp [avg]
  field_simp [hx,hy]
  ring

-- Propagation with one insertion D. No commutativity is needed.
def once {R : Type*} [Ring R] (T D : R) : ℕ → R
  | 0 => 0
  | n+1 => once T D n*T+T^n*D

theorem split_once {R : Type*} [Ring R] (T D : R) (n m : ℕ) :
    once T D (n+m)=once T D n*T^m+T^n*once T D m := by
  induction m with
  | zero => simp [once]
  | succ m ih =>
    change once T D (n+m)*T+T^(n+m)*D =
      once T D n*T^(m+1)+T^n*(once T D m*T+T^m*D)
    rw [ih,pow_add,pow_succ]
    simp only [add_mul,mul_add,mul_assoc]
    abel

end Chord92
