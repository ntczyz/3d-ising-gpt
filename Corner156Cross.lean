import Corner156
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
open Finset Tile148 Pauli149 Mirror150 Bridge155 Corner155 Flip155
open scoped BigOperators Matrix
noncomputable section
namespace Corner156
variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
local notation "U" => Config I

def weight (t : ℝ) (F : Finset (I×I)) (c : U) (n : ℕ) : Line U n → ℝ :=
  wire (plane t F) (V t) c

def scale (t : ℝ) (F : Finset (I×I)) (n : ℕ) := rho t F n * wirePair t F n

theorem as_product (t : ℝ) (F : Finset (I×I)) (c : U) (n : ℕ) :
    dressed t F c n = Matrix.diagonal (weight t F c n)*square (plane t F) (V t) n := by
  ext u v
  rw [Matrix.diagonal_mul]
  rfl

theorem reverse (t : ℝ) (F : Finset (I×I)) (b c : U) (n : ℕ) :
    (twist b (dressed t F c n))ᵀ = twist b (square (plane t F) (V t) n) *
      Matrix.diagonal (fun x => weight t F c n (alt b x)) := by
  ext x y
  rw [Matrix.transpose_apply,Matrix.mul_diagonal,twist,twist,dressed,mul_comm]
  exact congrArg (· * weight t F c n (alt b y)) (rect_swap _ _ (alt b y) (alt b x))

theorem cross (t : ℝ) (F : Finset (I×I)) (b : U) (hb : ∀ e∈F,b e.1≠b e.2)
    (c : U) (n : ℕ) :
    dressed t F c n * Matrix.diagonal sign *
      (twist (opp b) (dressed t F (Tile148.flip b c) n))ᵀ =
      scale t F n • Matrix.diagonal sign := by
  rw [as_product,reverse,mul_assoc,mul_assoc,←mul_assoc (square _ _ n),←mul_assoc (square _ _ n * _),
    duality t F (opp b) (opp_edge _ _ hb),Matrix.smul_mul,Matrix.mul_smul,
    Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  ext u v
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_apply,scale]
  by_cases e : u=v
  · subst v
    rw [if_pos rfl,if_pos rfl,←wire_pair t F b hb c u]
    unfold weight
    ring
  · simp [e]

theorem positive {t : ℝ} (ht : 0<t) (lt : t<1) (F : Finset (I×I)) (n : ℕ) :
    0<scale t F n := by
  have p : 0<1-t^2 := by nlinarith
  unfold scale rho wirePair dPair vPair
  positivity

theorem sign_unit (x : Line U n) : sign x * sign x = 1 := by
  rw [sign,←prod_mul_distrib]
  simp [parity_sq]

theorem sign_ne (x : Line U n) : sign x ≠ 0 := by
  intro e
  have k := sign_unit x
  rw [e,zero_mul] at k
  exact zero_ne_one k

theorem cross_det (t : ℝ) (F : Finset (I×I)) (b : U) (hb : ∀ e∈F,b e.1≠b e.2)
    (c : U) (n : ℕ) :
    (dressed t F c n).det * (dressed t F (Tile148.flip b c) n).det =
      scale t F n ^ Fintype.card (Line U n) := by
  have e := congrArg Matrix.det (cross t F b hb c n)
  have k : ∀ A : Sq (Line U n), (twist (opp b) A).det=A.det :=
    fun A => Matrix.det_submatrix_equiv_self
      (Equiv.ofBijective _ (alt_sq (n:=n) (opp b)).bijective) A
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,k,Matrix.det_smul,
    Matrix.det_diagonal,mul_right_comm] at e
  exact mul_right_cancel₀ (prod_ne_zero_iff.mpr (fun _ _ => sign_ne _)) e

#print axioms cross
#print axioms positive
#print axioms cross_det
end Corner156
