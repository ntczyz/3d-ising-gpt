import Mathlib.Algebra.Polynomial.Coeff

namespace HeightDifference139
open Polynomial

def delta {M : Type*} [Sub M] (f : ℕ → M) : ℕ → ℕ → M
  | 0, n => f n
  | r+1, n => delta f r (n+1) - delta f r n

theorem sandwich {S : Type*} [Ring S] (U T V : S) (r n : ℕ) :
    delta (fun j => U*T^j*V) r n = U*T^n*(T-1)^r*V := by
  induction r generalizing n with
  | zero => simp [delta]
  | succ r ih =>
    rw [delta, ih (n+1), ih n]
    simp only [pow_succ T n, pow_succ' (T-1) r, sub_mul, mul_sub,
      mul_one, one_mul, mul_assoc]

variable {R : Type*} [Ring R]

theorem graded (U S V : R[X]) (r n : ℕ) :
    delta (fun j => U*(1+X*S)^j*V) r n =
      X^r * (U*(1+X*S)^n*S^r*V) := by
  rw [sandwich, add_sub_cancel_left, (commute_X S).mul_pow]
  let T : R[X] := 1+X*S
  change U*T^n*(X^r*S^r)*V = X^r*(U*T^n*S^r*V)
  calc
    _ = ((U*T^n)*X^r)*S^r*V := by simp only [mul_assoc]
    _ = (X^r*(U*T^n))*S^r*V := by rw [(commute_X_pow (U*T^n) r).eq]
    _ = _ := by simp only [mul_assoc]

theorem pass_coeff (f : ℕ → R[X]) (r n d : ℕ) :
    delta (fun j => (f j).coeff d) r n = (delta f r n).coeff d := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih => simp only [delta, ih, coeff_sub]

theorem degree_bound (U S V : R[X]) (r n d : ℕ) (h : d < r) :
    delta (fun j => (U*(1+X*S)^j*V).coeff d) r n = 0 := by
  rw [pass_coeff, graded, coeff_X_pow_mul', if_neg (Nat.not_le_of_lt h)]

theorem top_difference (U S V : R[X]) (r n : ℕ) :
    delta (fun j => (U*(1+X*S)^j*V).coeff r) r n =
      U.coeff 0 * (S.coeff 0)^r * V.coeff 0 := by
  rw [pass_coeff, graded, coeff_X_pow_mul']
  have pow0 (p : R[X]) (j : ℕ) : (p^j).coeff 0 = p.coeff 0 ^ j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, mul_coeff_zero, ih, pow_succ]
  simp [mul_coeff_zero, pow0]

#print axioms degree_bound
#print axioms top_difference
end HeightDifference139
