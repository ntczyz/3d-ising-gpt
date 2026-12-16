import Mathlib.Tactic.Ring


namespace Saturate208
variable {B : Type} [CommRing B]

def orbit (w : B) : ℕ → B
  | 0 => 0
  | n+1 => orbit w n + w^(2^n)

theorem double_power (h : (4:B) = 0) (w : B) (n : ℕ) :
    (w-w^2)^(2^(n+1)) = (w^(2^n))^2 + 2*(w^(2^n))^3 + (w^(2^n))^4 := by
  induction n with
  | zero =>
    simp only [pow_zero,pow_one,show 2^(0+1) = 2 by rfl]
    calc
      _ = w^2 + 2*w^3 + w^4 - 4*w^3 := by ring
      _ = _ := by rw [h,zero_mul,sub_zero]
  | succ n ih =>
    rw [pow_succ 2 (n+1),pow_mul,ih,pow_succ 2 n,pow_mul w]
    generalize w^(2^n) = x
    calc
      _ = (x^2)^2 + 2*(x^2)^3 + (x^2)^4 + 4*(x^5+x^6+x^7) := by ring
      _ = _ := by rw [h,zero_mul,add_zero]

/-- The full endpoint term is retained, so the identity holds even
    before passing to the coefficientwise limit. -/
theorem binary_sum (h : (4:B) = 0) (w : B) (n : ℕ) :
    orbit (w-w^2) (n+1) =
    w + 2*(orbit (w^2) n + orbit (w^3) n - w^2) + w^(2^(n+1)) := by
  induction n with
  | zero => simp only [orbit,pow_zero,pow_one,show 2^(0+1) = 2 by rfl]; ring
  | succ n ih =>
    rw [orbit,ih,double_power h,orbit,orbit]
    rw [pow_succ 2 (n+1),pow_mul w,pow_succ 2 n,pow_mul w]
    rw [←pow_mul w 2,←pow_mul w 3,mul_comm 2 (2^n),mul_comm 3 (2^n),
      pow_mul w (2^n) 2,pow_mul w (2^n) 3]
    ring

/-- u=z², w=u/(1+u).  The left side is u-z*C₂ modulo 4. -/
theorem primary_energy (h : (4:B) = 0) {u w : B} (hw : (1+u)*w = u)
    (n : ℕ) (ht : w^(2^(n+1)) = 0) :
    u-(2*w-(1+u)*orbit (w-w^2) (n+1)) =
    2*(1+u)*(orbit (w^2) n + orbit (w^3) n) := by
  rw [binary_sum h,ht]
  calc
    _ = 2*(1+u)*(orbit (w^2) n + orbit (w^3) n) +
      (-1-2*w)*((1+u)*w-u) := by ring
    _ = _ := by rw [hw,sub_self,mul_zero,add_zero]

#print axioms double_power
#print axioms binary_sum
#print axioms primary_energy
end Saturate208
