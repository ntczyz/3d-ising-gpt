import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The complete n-sum of the first two orders of the four-point cluster.
A formal identity over any commutative ring, with t still a parameter.
The indeterminate of the power series is the distance variable z. -/
namespace Resolvent188
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]

def first (n : ℕ) : R := 168*(n:R)^2+568*n+776
def G (a : R) : PowerSeries R :=
  mk (fun n => first n * a^n)

def lag (a : R) (f : PowerSeries R) := f - C R a * (X*f)

theorem at_zero (a : R) (f : PowerSeries R) :
    coeff R 0 (lag a f) = coeff R 0 f := by
  rw [lag,map_sub,coeff_C_mul,coeff_zero_eq_constantCoeff_apply (X*f),
      map_mul,constantCoeff_X,zero_mul,mul_zero,sub_zero]

theorem advance (a : R) (f : PowerSeries R) (n : ℕ) :
    coeff R (n+1) (lag a f) = coeff R (n+1) f - a*coeff R n f := by
  rw [lag,map_sub,coeff_C_mul,coeff_succ_X_mul]

theorem truncate (a : R) (n : ℕ) :
    coeff R (n+3) (lag a (lag a (lag a (G a)))) = 0 := by
  simp only [advance,G,coeff_mk,first,Nat.cast_succ,pow_succ]
  ring

def numerator (a : R) : PowerSeries R :=
  C R 776 - C R (816*a)*X + C R (376*a^2)*X^2

theorem cubic (a : R) :
    (1-C R a*X)^3 * G a = numerator a := by
  have h : (1-C R a*X)^3 * G a = lag a (lag a (lag a (G a))) := by
    unfold lag
    ring
  rw [h]
  ext n
  cases n  -- three initial coefficients and the tail
  · simp only [at_zero,G,coeff_mk,first,numerator,map_add,map_sub,
      coeff_C_mul,coeff_C,coeff_X,coeff_X_pow]
    norm_num
  · rename_i n
    cases n with
    | zero =>
      simp only [advance,at_zero,G,coeff_mk,first,numerator,map_add,map_sub,
        coeff_C_mul,coeff_C,coeff_X,coeff_X_pow]
      norm_num
      ring
    | succ n =>
      cases n with
      | zero =>
        simp only [advance,at_zero,G,coeff_mk,first,numerator,map_add,map_sub,
          coeff_C_mul,coeff_C,coeff_X,coeff_X_pow]
        norm_num
        ring
      | succ n =>
        rw [truncate]
        simp only [numerator,map_add,map_sub,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow]
        simp

def L (a : R) : PowerSeries R := mk (fun n => a^n)

theorem simple (a : R) : (1-C R a*X)*L a = 1 := by
  have h : (1-C R a*X)*L a = lag a (L a) := by unfold lag; ring
  rw [h]
  ext n
  cases n with
  | zero => rw [at_zero,L,coeff_mk,pow_zero,coeff_zero_one]
  | succ n =>
    rw [advance,L,coeff_mk,coeff_mk,pow_succ',sub_self,coeff_one,if_neg (by omega)]

def band (t : R) : PowerSeries R :=
  C R (24*t^8)*L (t^4) + C R (t^10)*G (t^4)

theorem terms (t : R) (n : ℕ) :
    coeff R n (band t) = 24*t^(4*n+8) + first n*t^(4*n+10) := by
  rw [band,map_add,coeff_C_mul,coeff_C_mul,L,G,coeff_mk,coeff_mk,
      pow_add,pow_add,pow_mul]
  ring

theorem summed (t : R) :
    (1-C R (t^4)*X)^3 * band t =
      C R (24*t^8)*(1-C R (t^4)*X)^2 + C R (t^10)*numerator (t^4) := by
  let d := (1-C R (t^4)*X)
  calc
    _ = C R (24*t^8)*d^2*(d*L (t^4)) + C R (t^10)*(d^3*G (t^4)) := by
      dsimp only [band,d]
      ring
    _ = _ := by dsimp only [d]; rw [simple,cubic,mul_one]

#print axioms truncate
#print axioms cubic
#print axioms simple
#print axioms terms
#print axioms summed
end
end Resolvent188
