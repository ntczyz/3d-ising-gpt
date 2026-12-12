import Pauli149Sector
import Mathlib.Data.Real.Sqrt
open scoped BigOperators Matrix
namespace Pauli149
open Finset Tile148
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

-- q=exp(K), t=(q-q⁻¹)/(q+q⁻¹).
def compatible (q t : ℝ) : Prop := t*(q+q⁻¹)=q-q⁻¹
def scale (q : ℝ) (E : Finset (I × I)) := ((q+q⁻¹)/2)^E.card

theorem choose_t (q : ℝ) (hq : 0<q) :
    compatible q ((q-q⁻¹)/(q+q⁻¹)) :=
  div_mul_cancel₀ _ (by positivity)

theorem plane_scale (q t : ℝ) (hc : compatible q t) (E : Finset (I × I)) (x : Config I) :
    boltzmann q E x = scale q E * plane t E x := by
  unfold scale boltzmann plane
  rw [←prod_const, ←prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  unfold compatible at hc
  cases a : x e.1 <;> cases b : x e.2 <;> norm_num [pair,spin,a,b] <;> linarith

def physical (t q : ℝ) (E : Finset (I × I)) : Mat I := V t * Matrix.diagonal (boltzmann q E)
def reverse (t q : ℝ) (E : Finset (I × I)) : Mat I :=
    Matrix.diagonal (fun x => (boltzmann q E x)⁻¹) * V t⁻¹

theorem physical_scale (q t : ℝ) (hc : compatible q t) (E : Finset (I × I)) :
    physical t q E = scale q E • forward t E := by
  ext x y
  rw [physical,forward,Matrix.mul_diagonal,Matrix.smul_apply,Matrix.mul_diagonal,
    plane_scale _ _ hc,smul_eq_mul,mul_left_comm]

theorem reverse_scale (q t : ℝ) (hc : compatible q t) (E : Finset (I × I)) :
    reverse t q E = (scale q E)⁻¹ • back t E := by
  ext x y
  rw [reverse,back,Matrix.diagonal_mul,Matrix.smul_apply,Matrix.diagonal_mul,
    plane_scale _ _ hc,smul_eq_mul,mul_inv,mul_assoc]

theorem scalar_cancel (t q : ℝ) (hq : 0<q) (hc : compatible q t)
    (E : Finset (I × I)) (M : Mat I) :
    reverse t q E * M * physical t q E = back t E * M * forward t E := by
  rw [physical_scale _ _ hc,reverse_scale _ _ hc,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,inv_mul_cancel (show scale q E ≠ 0 by unfold scale; positivity),
    one_smul]

theorem right_orthogonal (z : Config I) : U z * (U z)ᵀ=1 := by
  ext x y
  rw [left_U, Matrix.transpose_apply, Matrix.one_apply]
  by_cases h : x=y
  · subst y
    simp [U,flip_twice,parity_sq]
  · simp [U,flip_twice,h,Ne.symm h]

theorem undo_left (t q : ℝ) (ht : t ≠ 0)
    (E : Finset (I × I)) (z : Config I) (hz : ∀ e ∈ E, z e.1 ≠ z e.2) :
    (U z)ᵀ * reverse t q E = (t⁻¹ ^ Fintype.card I) • ((physical t q E)ᵀ * (U z)ᵀ) := by
  have h : reverse t q E * U z = (t⁻¹ ^ Fintype.card I) • (U z * (physical t q E)ᵀ) :=
    inverse_step _ _ ht _ (boltzmann_flip _ _ _ hz)
  calc
    _ = (U z)ᵀ * (reverse t q E * U z) * (U z)ᵀ := by
      rw [mul_assoc, mul_assoc, right_orthogonal, mul_one]
    _ = _ := by rw [h,Matrix.mul_smul,←mul_assoc (U z)ᵀ,U_orthogonal,one_mul,Matrix.smul_mul]

def half (q : ℝ) (E : Finset (I × I)) (x : Config I) := Real.sqrt (boltzmann q E x)
def halfInv (q : ℝ) (E : Finset (I × I)) (x : Config I) := (half q E x)⁻¹
def T (t q : ℝ) (E : Finset (I × I)) : Mat I :=
    Matrix.diagonal (half q E) * V t * Matrix.diagonal (half q E)

theorem half_pos (q : ℝ) (hq : 0<q) (E : Finset (I × I)) (x : Config I) :
    0 < half q E x := by
  apply Real.sqrt_pos.mpr
  apply prod_pos
  intro i _
  split <;> positivity

theorem half_square (q : ℝ) (hq : 0<q) (E : Finset (I × I)) (x : Config I) :
    half q E x ^ 2 = boltzmann q E x := by
  exact Real.sq_sqrt (by
    apply prod_nonneg
    intro e _
    split <;> positivity)

theorem right_dress (t q : ℝ) (hq : 0<q) (E : Finset (I × I)) :
    physical t q E * Matrix.diagonal (halfInv q E) = Matrix.diagonal (halfInv q E) * T t q E := by
  ext x y
  rw [physical,T,Matrix.mul_diagonal,Matrix.mul_diagonal,
      Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.diagonal_mul,
      ←half_square _ hq E y, halfInv, halfInv]
  have hx := (half_pos q hq E x).ne'
  have hy := (half_pos q hq E y).ne'
  field_simp
  ring

theorem left_dress (t q : ℝ) (hq : 0<q) (E : Finset (I × I)) :
    Matrix.diagonal (halfInv q E) * (physical t q E)ᵀ = T t q E * Matrix.diagonal (halfInv q E) := by
  have h := congrArg Matrix.transpose (right_dress t q hq E)
  have symm : (T t q E)ᵀ=T t q E := by
    rw [T, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, V_symm,mul_assoc]
  simpa only [Matrix.transpose_mul, Matrix.diagonal_transpose,symm] using h

def Y (q : ℝ) (E : Finset (I × I)) (z : Config I) (M : Mat I) : Mat I :=
    Matrix.diagonal (halfInv q E) * ((U z)ᵀ * M) * Matrix.diagonal (halfInv q E)

theorem sandwich (t q : ℝ) (ht : t ≠ 0) (hq : 0<q) (hc : compatible q t)
    (E : Finset (I × I)) (z : Config I) (hz : ∀ e ∈ E, z e.1 ≠ z e.2) (M : Mat I) :
    Y q E z (back t E * M * forward t E) =
      (t⁻¹ ^ Fintype.card I) • (T t q E * Y q E z M * T t q E) := by
  rw [←scalar_cancel t q hq hc, Y,Y, ←mul_assoc (U z)ᵀ, ←mul_assoc (U z)ᵀ,undo_left t q ht E z hz,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
  simp only [mul_assoc]
  rw [right_dress t q hq, ←mul_assoc (Matrix.diagonal _) (physical t q E)ᵀ,
    left_dress t q hq]
  simp only [mul_assoc]

#print axioms plane_scale
#print axioms scalar_cancel
#print axioms undo_left
#print axioms half_square
#print axioms sandwich
end
end Pauli149
