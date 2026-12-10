import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.Abel

namespace DefectTransfer139

open Polynomial

variable {R : Type*} [Semiring R]

/-- Keep the order of factors, including for matrix-valued transfers. -/
theorem product_first (p q : R[X]) :
    (p*q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

theorem product_second (p q : R[X]) :
    (p*q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 +
      p.coeff 2 * q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

/-- One quadratic insertion or two ordered linear insertions exhaust the
second coefficient for an arbitrary number of identical transfer layers. -/
theorem layer_coefficients (T : R[X]) (h : T.coeff 0 = 1) (n : ℕ) :
    (T^n).coeff 0 = 1 ∧
    (T^n).coeff 1 = n • T.coeff 1 ∧
    (T^n).coeff 2 = n • T.coeff 2 + n.choose 2 • (T.coeff 1 * T.coeff 1) := by
  induction n with
  | zero => simp [coeff_one]
  | succ n ih =>
    obtain ⟨c, a, b⟩ := ih
    rw [pow_succ]
    refine ⟨by simp [c, h], ?_, ?_⟩
    · rw [product_first, c, a, h, one_mul, mul_one, succ_nsmul]
      exact add_comm _ _
    · rw [product_second, c, a, b, h, one_mul, mul_one, smul_mul_assoc,
          succ_nsmul, Nat.choose_succ_succ n 1, Nat.choose_one_right, add_nsmul]
      abel

/-- Left and right endpoint defects remain on their respective sides of the
transfer insertions. The endpoints need not commute with the transfer. -/
theorem capped_second (U T V : R[X]) (h : T.coeff 0 = 1) (n : ℕ) :
    (U*T^n*V).coeff 2 =
      U.coeff 0 * V.coeff 2 +
      (U.coeff 0 * (n • T.coeff 1) + U.coeff 1) * V.coeff 1 +
      (U.coeff 0 * (n • T.coeff 2 + n.choose 2 • (T.coeff 1 * T.coeff 1)) +
        U.coeff 1 * (n • T.coeff 1) + U.coeff 2) * V.coeff 0 := by
  obtain ⟨c, a, b⟩ := layer_coefficients T h n
  rw [product_second (U*T^n) V, mul_coeff_zero, product_first, product_second]
  simp only [c, a, b, mul_one]

#print axioms layer_coefficients
#print axioms capped_second

/-- At any fixed transverse degree, powers of a constant-identity transfer
are a finite binomial sum in the layer number. No commutation between the
different coefficients of the transfer is used. -/
theorem layer_all_orders (T : R[X]) (h : T.coeff 0 = 1) (n d : ℕ) :
    (T^n).coeff d = ∑ j ∈ Finset.range (d+1),
      (T.divX^j).coeff (d-j) * (n.choose j : R) := by
  let S := T.divX
  let f : ℕ → R := fun j =>
    (if j ≤ d then (S^j).coeff (d-j) else 0) * (n.choose j : R)
  have split : X*S+1 = T := by simpa [S,h] using X_mul_divX_add T
  have raw : (T^n).coeff d = ∑ j ∈ Finset.range (n+1), f j := by
    conv_lhs => rw [← split, (Commute.one_right (X*S)).add_pow]
    rw [← lcoeff_apply, map_sum]
    simp only [lcoeff_apply, one_pow, mul_one, coeff_mul_natCast,
      (commute_X S).mul_pow, coeff_X_pow_mul', f]
  rw [raw]
  have left : ∑ j ∈ Finset.range (n+1), f j =
      ∑ j ∈ Finset.range (n+d+1), f j := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    simp only [Finset.mem_range] at hj
    simp [f, Nat.choose_eq_zero_of_lt (show n < j by omega)]
  rw [left]
  have right : ∑ j ∈ Finset.range (d+1), f j =
      ∑ j ∈ Finset.range (n+d+1), f j := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    simp only [Finset.mem_range] at hj
    simp [f, show ¬ j ≤ d by omega]
  rw [← right]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_range] at hj
  simp [f, S, show j ≤ d by omega]

#print axioms layer_all_orders

end DefectTransfer139
