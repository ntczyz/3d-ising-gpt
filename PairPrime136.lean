import Mathlib.Algebra.Group.Units
import Mathlib.Data.Nat.Prime
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Ring

namespace Ising.PairPrime136

/-- Removing a unit from a Frobenius-type functional equation. -/
theorem reciprocalSucc {R : Type*} [CommMonoid R] (g : Rˣ) (P : R) (n : ℕ)
    (h : (g : R) = P * (g : R) ^ (n + 1)) : (↑(g⁻¹) : R) ^ n = P := by
  have cancel (k : ℕ) : (g : R) ^ k * (↑(g⁻¹) : R) ^ k = 1 := by
    rw [← mul_pow]
    simp
  calc
    (↑(g⁻¹) : R) ^ n = (g : R) * (↑(g⁻¹) : R) ^ (n + 1) := by
      rw [pow_succ', ← mul_assoc]
      simp
    _ = (P * (g : R) ^ (n + 1)) * (↑(g⁻¹) : R) ^ (n + 1) :=
      congrArg (fun x : R => x * (↑(g⁻¹) : R) ^ (n + 1)) h
    _ = P := by rw [mul_assoc, cancel, mul_one]

theorem reciprocalPrime {R : Type*} [CommMonoid R] (g : Rˣ) (P : R) {p : ℕ}
    (hp : p.Prime) (h : (g : R) = P * (g : R) ^ p) :
    (↑(g⁻¹) : R) ^ (p - 1) = P := by
  have e : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  exact reciprocalSucc g P (p - 1) (by simpa only [e] using h)

#print axioms reciprocalPrime

open Polynomial

private def binom3 (m k : ℕ) : ZMod 3 := m.choose k

private theorem rows (m k : ℕ) :
    binom3 (3*m) k = if 3 ∣ k then binom3 m (k/3) else 0 := by
  let f : Polynomial (ZMod 3) := X + 1
  have h : expand (ZMod 3) 3 (f ^ m) = f ^ (3 * m) := by
    rw [map_pow, pow_mul]
    congr 1
    dsimp [f]
    rw [map_add, expand_X, map_one, add_pow_char, one_pow]
  have hh := congrArg (fun a : Polynomial (ZMod 3) => a.coeff k) h.symm
  simpa only [f, coeff_X_add_one_pow, coeff_expand (by decide : 0 < 3), binom3] using hh

private theorem digit0 (m k : ℕ) : binom3 (3*m) (3*k) = binom3 m k := by
  rw [rows, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by decide)]

private theorem digit1 (m k : ℕ) : binom3 (3*m) (3*k+1) = 0 := by
  rw [rows, if_neg (by omega)]

private theorem digit2 (m k : ℕ) : binom3 (3*m) (3*k+2) = 0 := by
  rw [rows, if_neg (by omega)]

private theorem step (m k : ℕ) :
    binom3 (m+1) (k+1) = binom3 m k + binom3 m (k+1) := by
  simp only [binom3, Nat.choose_succ_succ', Nat.cast_add]

def centralSquare (j : ℕ) : ZMod 3 := binom3 (2*j) j ^ 2

theorem centralDigits (n : ℕ) :
    centralSquare (3*n) = centralSquare n ∧
    centralSquare (3*n+1) = centralSquare n ∧
    centralSquare (3*n+2) = 0 := by
  unfold centralSquare
  constructor
  · rw [show 2*(3*n)=3*(2*n) by omega, digit0]
  constructor
  · cases n with
    | zero => decide
    | succ n =>
      let m := 2*(n+1)
      have h : binom3 (3*m+2) (3*(n+1)+1) = binom3 m (n+1) + binom3 m (n+1) := by
        rw [step, step (3*m) (3*(n+1)), show 3*(n+1)=3*n+2+1 by omega,
          step (3*m) (3*n+2), digit2, ← show 3*(n+1)=3*n+2+1 by omega,
          digit0, digit1, zero_add, add_zero]
      rw [show 2*(3*(n+1)+1)=3*m+2 by dsimp [m]; omega, h]
      have hs (a : ZMod 3) : (a+a)^2 = a^2 := by revert a; decide
      exact hs _
  · rw [show 2*(3*n+2)=3*(2*n+1)+1 by omega, step (3*(2*n+1)) (3*n+1),
      digit1, digit2, zero_add, zero_pow (by decide : 2 ≠ 0)]

#print axioms centralDigits

end Ising.PairPrime136
