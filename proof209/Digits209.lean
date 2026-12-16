import First208
import Mathlib.Tactic.LinearCombination

namespace Return209
open Saturate208
variable {R : Type} [CommRing R]

/-- Elementary symmetric function of order two in the first n
    successive squares, omitting self-pairs. -/
def pairSum (x : R) : ℕ → R
  | 0 => 0
  | n+1 => pairSum x n + orbit x n * x^(2^n)

theorem exact_carry (x : R) (n : ℕ) :
    (orbit x n)^2 + x = orbit x n + x^(2^n) + 2*pairSum x n := by
  induction n with
  | zero => simp [pairSum,orbit]
  | succ n ih =>
    rw [orbit,pairSum,pow_succ 2 n,pow_mul x]
    linear_combination ih

theorem pair_as (h : (2:R)=0) (x : R) (n : ℕ) :
    (pairSum x n)^2+pairSum x n = (x+x^(2^n))*(orbit x n + x) := by
  induction n with
  | zero =>
    simp only [pairSum,orbit,pow_zero,pow_one,zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_add,←two_mul,h,zero_mul]
  | succ n ih =>
    rw [pairSum,orbit,pow_succ 2 n,pow_mul x,square_sum h,mul_pow,
      add_add_add_comm,ih]
    have hr : (orbit x n)^2 = x+x^(2^n)+orbit x n := by
      have e := orbit_rel h x n
      rw [←e,add_assoc,←two_mul,h,zero_mul,add_zero]
    rw [hr]
    generalize orbit x n = a
    generalize x^(2^n) = b
    calc
      _ = (x+b^2)*(a+b+x)+2*(a*b) := by ring
      _ = _ := by rw [h,zero_mul,add_zero]

theorem pair_closed (h : (2:R)=0) (x : R) (n : ℕ) (he : x^(2^n)=0) :
    (pairSum x n)^2+pairSum x n=x*(orbit x n)^2 := by
  have e := orbit_rel h x n
  rw [he,add_zero] at e
  have clear (t : R) (eq : t^2+t=x) : x+t=t^2 := by rw [←eq,add_assoc,←two_mul,h,zero_mul,add_zero]
  rw [pair_as h,he,add_zero,add_comm (orbit x n) x,
    clear _ e]

/-- i+j=l, a=D(i), b=D(j), c=D₂(i), d=D₂(j), u=D(v^7).
    The coefficient two is cancelled in the source domain. -/
theorem read_digit [IsDomain R] [CharZero R] {F : Type} [CommRing F]
    (red : R →+* F) (h : (2:F)=0) {l E B a b c d u k : R}
    (hE : E = a+b+2*(u+l)+4*k)
    (hl : a^2 + b^2 + l = a+b+2*(c+d))
    (hB : 2*B = E^2+E-l) :
    red B = red (a+b+c+d+a*b+u) := by
  have he : B = a+b+c+d+a*b+u + 2*(k+(u+l+2*k)*(a+b+u+l+2*k)) := by
    apply mul_left_cancel₀ (by norm_num : (2:R) ≠ 0)
    rw [hB,hE]
    linear_combination hl
  rw [he,map_add,map_mul red 2,map_ofNat,h,zero_mul,add_zero]

#print axioms exact_carry
#print axioms pair_as
#print axioms pair_closed
#print axioms read_digit
end Return209
