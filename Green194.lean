import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring
/-! Exact binary impulse kernel. The coefficient ring may contain the two
periodic lateral translations, including their nilpotents. No division. -/
namespace Green194
open Polynomial
noncomputable section
variable {R : Type*} [CommRing R]
variable (h : R)
def D (q : ℕ) : R[X] := 1 + C (h^q) * X^q + X^(q+q)
def P : ℕ → R[X]
  | 0 => 1
  | r+1 => P r * D h (2^r)

def impulse : ℕ → R
  | 0 => 1
  | 1 => h
  | n+2 => h * impulse (n+1) + impulse n

theorem square (dbl : ∀ a:R,a+a=0) (m : ℕ) :
    D h m * D h m = D h (m+m) := by
  have z : ∀ a:R[X], a+a=0 := by
    intro a
    ext i
    simp [dbl]
  have sq (a b : R[X]) : (a+b)^2 = a^2+b^2 := by
    calc
      _ = a^2+b^2+(a*b+a*b) := by ring
      _ = _ := by rw [z,add_zero]
  unfold D
  rw [←pow_two,sq,sq,one_pow,mul_pow]
  simp only [pow_two,pow_add,map_mul]

theorem product (dbl : ∀ a:R,a+a=0) (r : ℕ) :
    P h r * D h 1 = D h (2^r) := by
  induction r with
  | zero => simp [P]
  | succ r ih =>
    rw [P,mul_right_comm,ih,square h dbl,pow_succ,Nat.mul_two]

theorem low (dbl : ∀ a:R,a+a=0) (r n : ℕ) (small : n<2^r) :
    (P h r * D h 1).coeff n=if n=0 then 1 else 0 := by
  rw [product h dbl,D]
  have s : n≠2^r+2^r := by omega
  rw [coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_X_pow,coeff_one,
      if_neg small.ne,if_neg s,add_zero,add_zero]

theorem expand (a : R[X]) : a * D h 1 = a+(C h*a)*X+a*X*X := by
  unfold D
  ring

theorem kernel (dbl : ∀ a:R,a+a=0) (r n : ℕ) (small : n<2^r) :
    (P h r).coeff n=impulse h n := by
  have z (a b : R) (hz : a+b=0) : a=b :=
    add_right_cancel (hz.trans (dbl b).symm)
  revert n
  refine Nat.twoStepInduction ?_ ?_ ?_
  · intro e
    have l := low h dbl r 0 e
    rw [expand] at l
    simpa [impulse] using l
  · intro e
    have l := low h dbl r 1 e
    have l0 := low h dbl r 0 (by omega)
    rw [expand] at l l0
    have v : (P h r).coeff 0=1 := by simpa using l0
    apply z
    simpa [impulse,Polynomial.coeff_mul_X,v] using l
  · intro k ih jh e
    have l := low h dbl r (k+2) e
    rw [expand,coeff_add,coeff_add,coeff_mul_X,coeff_C_mul,coeff_mul_X,
        coeff_mul_X,add_assoc,if_neg (by omega)] at l
    rw [impulse,←jh (by omega),←ih (by omega)]
    exact z _ _ l

#print axioms square
#print axioms product
#print axioms low
#print axioms kernel
end
end Green194
