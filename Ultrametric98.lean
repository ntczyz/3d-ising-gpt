import Mathlib.Algebra.Polynomial.Eval
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace Ultrametric98
open BigOperators

section Division
variable {R : Type*} [CommRing R]

-- The convolution (den*q)_n with the highest unknown separated off.
def conv (den q : ℕ → R) (n : ℕ) : R :=
  (∑ i : Fin n, q i * den (n-i)) + q n * den 0

noncomputable def quotient (num den : ℕ → R) (u : Rˣ) (n : ℕ) : R :=
  (↑u⁻¹ : R) * (num n - ∑ i : Fin n, quotient num den u i * den (n-i))
termination_by n
decreasing_by exact i.isLt

theorem conv_is_cauchy (den q : ℕ → R) (n : ℕ) :
    conv den q n = ∑ i ∈ Finset.range (n+1), q i * den (n-i) := by
  unfold conv
  rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
  simp

theorem division (num den : ℕ → R) (u : Rˣ) (unit : den 0 = ↑u) (n : ℕ) :
    conv den (quotient num den u) n = num n := by
  unfold conv
  rw [unit, quotient.eq_1 num den u n]
  rw [mul_comm _ (↑u : R), ← mul_assoc, u.mul_inv, one_mul]
  abel

theorem division_unique (num den q : ℕ → R) (u : Rˣ) (hu : den 0 = ↑u)
    (h : ∀ n, conv den q n = num n) (n : ℕ) : q n = quotient num den u n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have a := h n
    have b := division num den u hu n
    unfold conv at a b
    have sums : (∑ i : Fin n, q i * den (n-i)) =
        ∑ i : Fin n, quotient num den u i * den (n-i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [ih i i.isLt]
    rw [sums] at a
    have eq := add_left_cancel (a.trans b.symm)
    rw [hu] at eq
    simpa [mul_assoc] using congrArg (fun z : R => z * (↑u⁻¹ : R)) eq

end Division

section Evaluation
variable {F : Type*} [NormedField F]

-- Apply after mapping integer polynomial coefficients into F.
theorem local_estimate (A B C D H : Polynomial F) (t : F) (m : ℕ)
    (factor : A*D-C*B = Polynomial.X^m * H)
    (bunit : ‖B.eval t‖=1) (dunit : ‖D.eval t‖=1) (integral : ‖H.eval t‖≤1) :
    ‖A.eval t/B.eval t-C.eval t/D.eval t‖ ≤ ‖t‖^m := by
  have bn : B.eval t ≠ 0 := by
    intro eq
    simp [eq] at bunit
  have dn : D.eval t ≠ 0 := by
    intro eq
    simp [eq] at dunit
  have ev := congrArg (Polynomial.eval t) factor
  simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X] at ev
  have rat : A.eval t/B.eval t-C.eval t/D.eval t =
        (t^m*H.eval t)/(B.eval t*D.eval t) := by
    rw [← ev]
    field_simp
    ring
  rw [rat,norm_div,norm_mul,norm_pow,norm_mul,bunit,dunit,one_mul,div_one]
  simpa using mul_le_mul_of_nonneg_left integral (pow_nonneg (norm_nonneg t) m)

variable (ultra : ∀ x y : F, ‖x+y‖ ≤ max ‖x‖ ‖y‖)

theorem natural_bound (n : ℕ) : ‖(n:F)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (ultra _ _).trans (max_le ih (by simp))

theorem integer_bound (z : ℤ) : ‖(z:F)‖ ≤ 1 := by
  cases z with
  | ofNat n => simpa using natural_bound ultra n
  | negSucc n =>
    simpa only [Int.cast_negSucc, ← Nat.cast_succ, norm_neg] using natural_bound ultra (n+1)

theorem polynomial_bound (P : Polynomial ℤ) (t : F) (ht : ‖t‖≤1) :
    ‖P.eval₂ (Int.castRingHom F) t‖ ≤ 1 := by
  induction P using Polynomial.induction_on' with
  | h_add p q hp hq =>
    rw [Polynomial.eval₂_add]
    exact (ultra _ _).trans (max_le hp hq)
  | h_monomial n z =>
    rw [Polynomial.eval₂_monomial, norm_mul, norm_pow]
    exact mul_le_one (integer_bound ultra z) (pow_nonneg (norm_nonneg t) n)
      (pow_le_one n (norm_nonneg t) ht)

theorem one_plus_small (x : F) (hx : ‖x‖<1) : ‖1+x‖=1 := by
  apply le_antisymm
  · exact (ultra _ _).trans (max_le (by simp) hx.le)
  · by_contra! h
    have ub := ultra (1+x) (-x)
    simp only [add_neg_cancel_right,norm_one,norm_neg] at ub
    exact (not_lt_of_ge ub) (max_lt h hx)

theorem denominator_unit (P : Polynomial ℤ) (t : F) (ht : ‖t‖<1)
    (hc : P.coeff 0=1) : ‖P.eval₂ (Int.castRingHom F) t‖=1 := by
  have form := Polynomial.X_mul_divX_add P
  rw [hc] at form
  rw [←form, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
    Polynomial.eval₂_C,map_one,add_comm]
  apply one_plus_small ultra
  rw [norm_mul]
  exact lt_of_le_of_lt (by simpa using
    mul_le_mul_of_nonneg_left (polynomial_bound ultra P.divX t ht.le) (norm_nonneg t)) ht

theorem integral_local_estimate (A B C D : Polynomial ℤ) (t : F) (m : ℕ)
    (factor : Polynomial.X^m ∣ A*D-C*B) (ht : ‖t‖<1)
    (bc : B.coeff 0=1) (dc : D.coeff 0=1) :
    ‖A.eval₂ (Int.castRingHom F) t / B.eval₂ (Int.castRingHom F) t -
      C.eval₂ (Int.castRingHom F) t / D.eval₂ (Int.castRingHom F) t‖ ≤ ‖t‖^m := by
  obtain ⟨H,h⟩ := factor
  let f := Int.castRingHom F
  have fac : A.map f * D.map f - C.map f * B.map f =
      Polynomial.X^m * H.map f := by
    simpa using congrArg (Polynomial.map f) h
  simpa only [Polynomial.eval_map] using
    local_estimate (A.map f) (B.map f) (C.map f) (D.map f) (H.map f) t m fac
      (by simpa only [Polynomial.eval_map] using denominator_unit ultra B t ht bc)
      (by simpa only [Polynomial.eval_map] using denominator_unit ultra D t ht dc)
      (by simpa only [Polynomial.eval_map] using polynomial_bound ultra H t ht.le)

end Evaluation
end Ultrametric98
