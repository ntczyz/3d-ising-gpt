import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

namespace SixthRational139
open Polynomial
open scoped BigOperators
noncomputable section

/-- Thirteen independently counted transverse-degree-six coefficients. -/
def raw : List ℚ :=
  [2,118,1050,13682/3,13594,32262,197582/3,120854,204890,980354/3,
   496538,725318,3076430/3]

def den : List ℚ := [1,-1,-3,2,4,0,-4,-2,3,1,-1]
def num : List ℚ := [2,116,926,9482/3,18382/3,7558,6130,3162,924,346/3,8/3]

def convolution : List ℚ → List ℚ → ℕ → ℚ
  | [], _, _ => 0
  | x :: _, b, 0 => x * b.getD 0 0
  | x :: xs, b, n+1 => x * b.getD (n+1) 0 + convolution xs b n

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
/-- This includes the two zero consistency coefficients at n=11,12. -/
theorem thirteen : ∀ n : Fin 13,
    convolution den raw n.val = num.getD n.val 0 := by
  intro n
  fin_cases n <;> norm_num [raw,den,num,convolution,List.getD]

def poly : List ℚ → ℚ[X]
  | [] => 0
  | a :: xs => C a + X * poly xs

theorem coeff_poly (xs : List ℚ) (n : ℕ) : (poly xs).coeff n = xs.getD n 0 := by
  induction xs generalizing n with
  | nil => simp [poly]
  | cons a xs ih =>
    cases n with
    | zero => simp [poly]
    | succ n =>
      simp only [poly, coeff_add, coeff_C, Nat.succ_ne_zero, if_false, zero_add,
        coeff_X_mul, List.getD_cons_succ]
      exact ih n

/-- The finite convolution is the actual coefficient of the polynomial product. -/
theorem coeff_product (a b : List ℚ) (n : ℕ) :
    (poly a * poly b).coeff n = convolution a b n := by
  induction a generalizing n with
  | nil => simp [poly,convolution]
  | cons x xs ih =>
    cases n with
    | zero =>
      simp only [poly, add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul_zero,
        add_zero, coeff_poly, convolution]
    | succ n =>
      simp only [poly, add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul,
        coeff_poly, convolution, ih]

theorem deg_den : (poly den).natDegree = 10 := by
  apply Nat.le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_poly]
    exact List.getD_eq_default _ _ (show den.length ≤ n by change 11 ≤ n; omega)
  · apply le_natDegree_of_ne_zero
    norm_num [coeff_poly,den,List.getD]

def aux {R : Type*} [CommRing R] (u : R) : R :=
  4*u^6+161*u^5+887*u^4+1426*u^3+882*u^2+165*u+3

def universal {R : Type*} [CommRing R] (u : R) : R :=
  (1-u)^5*(1+u)^3*(1+u+u^2)

def extra {R : Type*} [CommRing R] (u : R) : R := (1+u)^2*(1+u+u^2)

theorem full_denominator : poly den = universal X := by
  simp [poly, den, universal]
  ring

theorem scale (a : ℚ) (xs : List ℚ) :
    C a * poly xs = poly (xs.map (a * ·)) := by
  induction xs with
  | nil => simp [poly]
  | cons b xs ih =>
    simp only [List.map_cons, poly, map_mul, ← ih]
    ring

theorem full_numerator :
    3 * poly num = 2*aux X*extra X := by
  rw [show (3 : ℚ[X]) = C (3 : ℚ) by simp, scale]
  have cleared : num.map (3 * ·) =
      [6,348,2778,9482,18382,22674,18390,9486,2772,346,8] := by norm_num [num]
  rw [cleared]
  simp [poly,aux,extra]
  ring

/-- Equality of rational functions through an exact cross product. -/
theorem cancel_factors :
    (poly num)*(3*(1-X)^5*(1+X)) = (2*aux X)*(poly den) := by
  rw [full_denominator]
  calc
    _ = (3*poly num)*((1-X)^5*(1+X)) := by ring
    _ = _ := by rw [full_numerator]; unfold extra universal; ring

/-- After the simple factor is removed, evaluation at -1 is nonzero. -/
theorem pole_at_neg_one :
    (2*aux (-1 : ℚ))/(3*(1-(-1 : ℚ))^5) = 1/2 := by norm_num [aux]

/-- A genuine numerator of degree ≤10 with the counted convolutions is unique. -/
theorem unique_numerator (P : ℚ[X]) (bnd : P.natDegree ≤ 10)
    (data : ∀ n ≤ 10, P.coeff n = convolution den raw n) : P = poly num := by
  have right : (poly num).natDegree ≤ 10 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_poly]
    exact List.getD_eq_default _ _ (show num.length ≤ n by change 11 ≤ n; omega)
  apply (ext_iff_natDegree_le bnd right).mpr
  intro n hn
  rw [data n hn,coeff_poly]
  exact thirteen ⟨n, by omega⟩

#print axioms thirteen
#print axioms coeff_product
#print axioms deg_den
#print axioms cancel_factors
#print axioms pole_at_neg_one
#print axioms unique_numerator

end
end SixthRational139
