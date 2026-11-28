import Hidden42
namespace Pole42
-- Removing the longitudinally odd hidden channel leaves exactly the
-- zero-field star sum on the smaller slice. This identity retains all K.
theorem star3 (a b c t : ℝ) :
    ((1+t*a)*(1+t*b)*(1+t*c)+(1-t*a)*(1-t*b)*(1-t*c))/2 =
        1+t^2*(a*b+a*c+b*c) ∧
    ((1+t*a)*(1+t*b)*(1+t*c)-(1-t*a)*(1-t*b)*(1-t*c))/2 =
        t*(a+b+c)+t^3*a*b*c := by constructor <;> ring

-- General Schur return identities with noncommuting operators.
theorem schur {A : Type*} [Ring A] (z p e f s inv x y : A)
    (hy : (z-s)*y=f*x) (leftInv : inv*(z-s)=1)
    (hx : z*x=p*x+e*y) :
    z*x=(p+e*inv*f)*x := by
  have rep : y=inv*(f*x) := by rw [←hy,←mul_assoc,leftInv,one_mul]
  rw [hx,rep,add_mul,mul_assoc,mul_assoc]

def geom {A : Type*} [Ring A] (s : A) : Nat → A
  | 0 => 0
  | n+1 => 1+s*geom s n
theorem telescopes {A : Type*} [Ring A] (s : A) (n : Nat) :
    (geom s n)*(1-s)=1-s^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom,add_mul,one_mul,mul_assoc,ih,mul_sub,mul_one,pow_succ']
    abel

theorem scalar_tail (a t z : ℝ) (ha : 0≤a) (ht : 0≤t) (ht1 : t<1)
    (hz : 0<z) (h : a≤z) (m : Nat) :
    0≤(t*a/z)^m/(z-t*a) ∧
    (t*a/z)^m/(z-t*a) ≤ t^m/(z*(1-t)) := by
  have he : t*a≤t*z := mul_le_mul_of_nonneg_left h ht
  have hden : 0<z*(1-t) := mul_pos hz (by linarith)
  have hd : z*(1-t)≤z-t*a := by nlinarith
  have hq : t*a/z≤t := (div_le_iff (by positivity)).2 (by nlinarith)
  have hp := pow_le_pow_left (show 0≤t*a/z by positivity) hq m
  exact ⟨div_nonneg (by positivity) (le_trans hden.le hd),
    div_le_div (by positivity) hp hden hd⟩
end Pole42

namespace Pole42
-- Orthogonal hidden-spin Walsh basis: direct multiplication, normalized vertical kernel.
theorem hidden_walsh (t u v a b : ℝ) :
    let even := ((1+t)*u*(a+b)+(1-t)*v*(a-b) +
                 (1-t)*u*(a+b)+(1+t)*v*(a-b))/4
    let odd := ((1+t)*u*(a+b)+(1-t)*v*(a-b) -
                ((1-t)*u*(a+b)+(1+t)*v*(a-b)))/4
    even=((u+v)/2)*a+((u-v)/2)*b ∧ odd=t*(((u-v)/2)*a+((u+v)/2)*b) := by
  dsimp; constructor <;> ring

theorem signed_insert_bound (delta w l a : ℝ) (hw : 0≤w) (hl : |l|≤delta) :
    |w*l*a^2| ≤ delta*(w*a^2) := by
  rw [abs_mul,abs_mul,abs_of_nonneg hw,abs_of_nonneg (sq_nonneg a)]
  calc _ ≤ w*delta*a^2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hw) (sq_nonneg _)
       _ = _ := by ring

-- If r(z) is the truncated largest-eigenvalue function, its monotonicity
-- and a tail bound at the exact root give a bound for the approximate root.
theorem root_error (r : ℝ → ℝ) (x y tol : ℝ) (hy : r y=y)
    (mono : ∀ a b, 0<a → a≤b → r b ≤ r a)
    (hx : 0<x) (hypos : 0<y) (trunc : r x≤x) (tail : x-r x≤tol) :
    y≤x ∧ x-y≤tol := by
  have h : y≤x := by
    by_contra hn
    have hab : x≤y := by linarith
    have h' := mono x y hx hab
    linarith
  have hl := mono y x hypos h
  exact ⟨h,by linarith⟩
end Pole42
