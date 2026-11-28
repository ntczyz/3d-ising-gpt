import Shell93
import Mathlib.Algebra.Polynomial.Coeff

namespace Fisher94
open Polynomial

-- Coefficients of the reciprocal-root product, computed without division.
def coeffs {R : Type*} [CommRing R] : List R → ℕ → R
  | [], k => if k=0 then 1 else 0
  | _::_, 0 => 1
  | t::ts,k+1 => coeffs ts (k+1)-t*coeffs ts k

theorem zero_coeff {R : Type*} [CommRing R] (ts : List R) : coeffs ts 0=1 := by
  cases ts <;> rfl

noncomputable def productPoly {R : Type*} [CommRing R] : List R → R[X]
  | [] => 1
  | t::ts => productPoly ts - (C t * productPoly ts)*X

theorem actual_coeff {R : Type*} [CommRing R] (ts : List R) (k : ℕ) :
    (productPoly ts).coeff k = coeffs ts k := by
  induction ts generalizing k with
  | nil => simp [productPoly,coeffs,Polynomial.coeff_one]
  | cons t ts ih =>
    cases k with
    | zero => simp [productPoly,ih,zero_coeff]
    | succ n => simp [productPoly,coeffs,Polynomial.coeff_mul_X,ih]

def newton6 {R : Type*} [CommRing R] (a b c d e f : R) : R :=
  a^6-6*a^4*b+6*a^3*c+9*a^2*b^2-6*a^2*d-12*a*b*c+6*a*e
    -2*b^3+6*b*d+3*c^2-6*f

theorem powerSum {R : Type*} [CommRing R] (ts : List R) :
    (ts.map (·^6)).sum = newton6 (coeffs ts 1) (coeffs ts 2)
      (coeffs ts 3) (coeffs ts 4) (coeffs ts 5) (coeffs ts 6) := by
  induction ts with
  | nil => norm_num [coeffs,newton6]
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    change _ = newton6 (coeffs ts 1-t*coeffs ts 0) (coeffs ts 2-t*coeffs ts 1)
      (coeffs ts 3-t*coeffs ts 2) (coeffs ts 4-t*coeffs ts 3)
      (coeffs ts 5-t*coeffs ts 4) (coeffs ts 6-t*coeffs ts 5)
    rw [zero_coeff]
    unfold newton6
    ring

theorem sparse_newton {R : Type*} [CommRing R] (ts : List R)
    (a : (productPoly ts).coeff 1=0) (b : (productPoly ts).coeff 2=0)
    (c : (productPoly ts).coeff 3=0) :
    (ts.map (·^6)).sum = -6*(productPoly ts).coeff 6 := by
  simp only [actual_coeff] at *
  rw [powerSum,a,b,c]
  simp [newton6]

theorem scale_count (m : ℕ) (h : 3≤m) :
    (22:ℤ)-51-7-3*((m-3:ℕ):ℤ) = -3*(m:ℤ)-27 := by
  rw [Nat.cast_sub h]
  push_cast
  ring

end Fisher94
