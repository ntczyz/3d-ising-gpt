import TraceThree136
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace ToeplitzCT136
open scoped BigOperators
open Equiv
noncomputable section

def signR {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R] (s : Perm I) : R :=
  ((Perm.sign s : ℤ) : R)

/-- Finite alternant contraction, with no Toeplitz or moment assumptions.
It applies in every commutative ring, even when the factorial is not a unit. -/
theorem double_alternant {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (M : Matrix I I R) :
    (∑ t : Perm I, ∑ s : Perm I, signR t * signR s * ∏ i, M (s i) (t i)) =
      (Fintype.card (Perm I) : R)*M.det := by
  classical
  have oneRow (t : Perm I) :
      (∑ s : Perm I, signR t * signR s * ∏ i, M (s i) (t i)) = M.det := by
    calc
      _ = signR t * (M.submatrix id t).det := by
        rw [Matrix.det_apply', Finset.mul_sum]
        exact Finset.sum_congr rfl (fun s _ => by simp [signR, Matrix.submatrix, mul_assoc])
      _ = M.det := by
        rw [Matrix.det_permute']
        rcases Int.units_eq_one_or (Perm.sign t) with ht|ht <;> simp [signR,ht]
  simp only [oneRow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem three (w : ℤ → ℚ) :
    (∑ t : Perm (Fin 3), ∑ s : Perm (Fin 3),
      signR t * signR s * ∏ i, w ((s i).val - (t i).val : ℤ)) =
       6*(Matrix.of (fun i j : Fin 3 => w (i.val - j.val : ℤ))).det := by
  have e := double_alternant (Matrix.of (fun i j : Fin 3 => w (i.val-j.val : ℤ)))
  simpa [Fintype.card_perm] using e

open LaurentPolynomial Polynomial

def circleWeight (j : ℕ) : LaurentPolynomial ℚ :=
  (1+T 1)^j * (1+T (-1))^j

theorem weight_clear (j : ℕ) :
    circleWeight j =
      toLaurent ((X+1 : Polynomial ℚ)^(2*j)) * T (-(j:ℤ)) := by
  have one : (1 + T (-1) : LaurentPolynomial ℚ) = (T 1+1)*T (-1) := by
    rw [add_mul,one_mul,←T_add]
    norm_num
  rw [circleWeight,one,mul_pow,←mul_assoc,add_comm 1 (T 1),←pow_add,
    show j+j = 2*j by omega]
  simp [T_pow]

private theorem natural_coeff (p : Polynomial ℚ) (k : ℕ) :
    toLaurent p (k : ℤ) = p.coeff k := by
  rw [toLaurent_apply]
  exact Finsupp.mapDomain_apply (Int.ofNat_injective) _ _

private theorem negative_coeff (p : Polynomial ℚ) (k : ℤ) (hk : k < 0) :
    toLaurent p k = 0 := by
  rw [toLaurent_apply]
  apply Finsupp.mapDomain_notin_range
  rintro ⟨a,ha⟩
  omega

theorem circle_coeff (j : ℕ) (d : ℤ) :
    circleWeight j d = ((2*j).choose (j+d.natAbs) : ℚ) := by
  rw [weight_clear]
  change (toLaurent ((X+1 : Polynomial ℚ)^(2*j)) *
    AddMonoidAlgebra.single (-(j:ℤ)) 1 : LaurentPolynomial ℚ) d = _
  rw [AddMonoidAlgebra.mul_single_apply, mul_one]
  cases d with
  | ofNat n =>
    rw [show Int.ofNat n - -(j:ℤ) = ((j+n : ℕ) : ℤ) by
         change (n:ℤ) - -(j:ℤ) = _; push_cast; omega,
      natural_coeff, coeff_X_add_one_pow]
    rfl
  | negSucc n =>
    change toLaurent _ (Int.negSucc n - -(j:ℤ)) = ((2*j).choose (j+(n+1)) : ℚ)
    have negId : Int.negSucc n = -(n:ℤ)-1 := by cases n <;> rfl
    by_cases h : n+1 ≤ j
    · rw [show Int.negSucc n - -(j:ℤ) = ((j-(n+1) : ℕ) : ℤ) by
          rw [negId, Nat.cast_sub h]; push_cast; omega,
        natural_coeff, coeff_X_add_one_pow]
      exact_mod_cast Nat.choose_symm_of_eq_add (show 2*j = (j-(n+1))+(j+(n+1)) by omega)
    · rw [negative_coeff _ _ (by rw [negId]; omega), Nat.choose_eq_zero_of_lt (by omega)]
      rfl

/-- Actual one-variable constant term of each separated monomial in the pair
of Weyl alternants with the unit-circle weight. -/
theorem shifted_CT (j : ℕ) (d : ℤ) :
    (circleWeight j * T d : LaurentPolynomial ℚ) 0 = ((2*j).choose (j+d.natAbs) : ℚ) := by
  change (circleWeight j * AddMonoidAlgebra.single d 1 : LaurentPolynomial ℚ) 0 = _
  rw [AddMonoidAlgebra.mul_single_apply, mul_one,zero_sub,circle_coeff,Int.natAbs_neg]

def expandedWeylCT (j : ℕ) : ℚ :=
  ∑ t : Perm (Fin 3), ∑ s : Perm (Fin 3), signR t * signR s *
    ∏ i, (circleWeight j * T ((s i).val - (t i).val : ℤ) : LaurentPolynomial ℚ) 0

theorem normalized_CT (j : ℕ) : expandedWeylCT j / 6 = TraceThree136.moment j := by
  let w := fun d : ℤ => ((2*j).choose (j+d.natAbs) : ℚ)
  have hm : Matrix.of (fun i k : Fin 3 => w (i.val-k.val : ℤ)) =
      TraceThree136.toeplitz ((2*j).choose j) ((2*j).choose (j+1)) ((2*j).choose (j+2)) := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [w,TraceThree136.toeplitz,Matrix.of_apply]
  have h := three w
  rw [hm] at h
  simp only [expandedWeylCT, shifted_CT]
  change (∑ t : Perm (Fin 3), ∑ s : Perm (Fin 3), signR t * signR s *
    ∏ i, w ((s i).val - (t i).val : ℤ)) / 6 = _
  rw [h,TraceThree136.moment]
  ring

abbrev Laurent3 := AddMonoidAlgebra ℚ (Fin 3 → ℤ)

/-- In independent variables, the coefficient array of the product is the
outer product of the three univariate coefficient arrays. -/
def separated (w : LaurentPolynomial ℚ) : Laurent3 :=
  Finsupp.onFinset (Fintype.piFinset fun _ : Fin 3 => w.support)
    (fun v => ∏ i, w (v i)) (by
      intro v hv
      apply Fintype.mem_piFinset.mpr
      intro i
      apply Finsupp.mem_support_iff.mpr
      intro hi
      exact hv (Finset.prod_eq_zero (Finset.mem_univ i) hi))

def expo (p : Perm (Fin 3)) (i : Fin 3) : ℤ := (p i).val

def alternant (d : ℤ) : Laurent3 := ∑ p : Perm (Fin 3),
  AddMonoidAlgebra.single (fun i => d * expo p i) (signR p)

def variableAt (d : ℤ) (i : Fin 3) : Laurent3 :=
  AddMonoidAlgebra.single (fun k => if k=i then d else 0) 1

private theorem permTerm (d : ℤ) (p : Perm (Fin 3)) :
    (∏ i, variableAt d i ^ (p i).val) =
      AddMonoidAlgebra.single (fun i => d * expo p i) (1 : ℚ) := by
  simp only [variableAt, AddMonoidAlgebra.single_pow, one_pow, Fin.prod_univ_three,
    AddMonoidAlgebra.single_mul_single, one_mul]
  congr 1
  funext k
  fin_cases k <;> simp [expo,Pi.add_apply,Pi.smul_apply,nsmul_eq_mul,mul_comm]

theorem alternant_product (d : ℤ) :
    alternant d = (variableAt d 1-variableAt d 0) * (variableAt d 2-variableAt d 0) *
      (variableAt d 2-variableAt d 1) := by
  let M := Matrix.of (fun a i : Fin 3 => variableAt d i ^ a.val)
  have h : alternant d = M.det := by
    rw [Matrix.det_apply',alternant]
    apply Finset.sum_congr rfl
    intro p _
    simp only [M, Matrix.of_apply, permTerm]
    rcases Int.units_eq_one_or (Perm.sign p) with hp | hp <;>
      simp [signR, hp]
  rw [h, Matrix.det_fin_three]
  simp [M]
  ring

def CT3 : Laurent3 →+ ℚ := Finsupp.applyAddHom 0

/-- Constant term of a single genuine three-variable Laurent polynomial,
with both Vandermonde determinants represented by their alternants. -/
theorem integral_CT (j : ℕ) :
    CT3 (alternant (-1) * alternant 1 * separated (circleWeight j)) / 6 =
      TraceThree136.moment j := by
  refine Eq.trans ?_ (normalized_CT j)
  apply congrArg (fun r : ℚ => r / 6)
  simp only [alternant, Finset.sum_mul, Finset.mul_sum, map_sum, expandedWeylCT]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro s _
  change ((AddMonoidAlgebra.single (fun i => -1 * expo t i) (signR t) *
    AddMonoidAlgebra.single (fun i => 1 * expo s i) (signR s) *
    separated (circleWeight j) : Laurent3) 0) = _
  rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_apply]
  apply congrArg (fun a : ℚ => signR t * signR s * a)
  simp only [separated, Finsupp.onFinset_apply]
  apply Finset.prod_congr rfl
  intro i _
  change circleWeight j (-(-1*expo t i + 1*expo s i)+0) =
    (circleWeight j * T (expo s i-expo t i) : LaurentPolynomial ℚ) 0
  change _ = (circleWeight j * AddMonoidAlgebra.single (expo s i-expo t i) 1 :
    LaurentPolynomial ℚ) 0
  rw [AddMonoidAlgebra.mul_single_apply,mul_one]
  congr 1
  ring

theorem integral_closed (j : ℕ) :
    CT3 (alternant (-1) * alternant 1 * separated (circleWeight j)) / 6 =
      4*(2*(j:ℚ)+1)^2*(j.centralBinom:ℚ)^3/((j+1)^3*(j+2)^2) :=
  (integral_CT j).trans (TraceThree136.moment_formula j)

#print axioms double_alternant
#print axioms three
#print axioms circle_coeff
#print axioms shifted_CT
#print axioms normalized_CT
#print axioms integral_CT
#print axioms integral_closed
#print axioms alternant_product
end
end ToeplitzCT136
