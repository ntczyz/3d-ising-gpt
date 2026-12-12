import Mirror150Physical
import Channel154
open Mirror150 Tile148 Pauli149 Finset Matrix
open scoped BigOperators
noncomputable section
namespace Contact154
variable {I : Type*} [DecidableEq I] [Fintype I]
variable {A B : Mat I} {t : ℝ}

def Z (i : I) : Mat I := diagonal (fun x => spin (x i))
def P (i : I) : Mat I := Matrix.of fun x y => if changeAt i x=y then 1 else 0
def bracket (A B : Mat I) := A*B-B*A
def Quiet (A B : Mat I) := A*B=B*A
def Loud (A B : Mat I) := IsUnit (bracket A B)

theorem left_P (A : Mat I) (i : I) (x y : Config I) : (P i*A) x y=A (changeAt i x) y := by
  simp [P,Matrix.mul_apply,ite_mul]

theorem right_P (A : Mat I) (i : I) (x y : Config I) : (A*P i) x y=A x (changeAt i y) := by
  have k (a : Config I) : changeAt i a=y ↔ a=changeAt i y := (flip_iff _ a y).symm
  simp [P,Matrix.mul_apply,k,mul_ite]

theorem change (i : I) (x : Config I) (j : I) :
    changeAt i x j = if j=i then !(x i) else x j := by
  by_cases e : j=i <;> simp [changeAt,Tile148.flip,mask,e]

theorem diag_unit (d : Config I → ℝ) (hd : ∀ x, d x≠0) :
    IsUnit (diagonal d) := by
  apply isUnit_iff_exists.mpr
  refine ⟨diagonal (fun x => (d x)⁻¹),?_,?_⟩ <;>
    rw [diagonal_mul_diagonal] <;> simp [hd]

theorem P_unit (i : I) : IsUnit (P i) := by
  have e : P i*P i=1 := by
    ext x y
    rw [left_P]
    simp only [P,Matrix.of_apply,show changeAt i (changeAt i x)=x from change_twice i x,
      Matrix.one_apply]
  exact isUnit_iff_exists.mpr ⟨_,e,e⟩

theorem Z_unit (i : I) : IsUnit (Z i) := by
  apply diag_unit
  intro x
  cases x i <;> norm_num [spin]

theorem scalar_unit {s : ℝ} (sp : s≠0) (a : IsUnit A) : IsUnit (s • A) := by
  have e : s • A=diagonal (fun _ : Config I => s)*A := by
    ext x y
    rw [diagonal_mul,Matrix.smul_apply,smul_eq_mul]
  rw [e]
  exact (diag_unit _ (fun _ => sp)).mul a

theorem Z_quiet (A : Mat I) (i : I) (h : Quiet A (Z i))
    (x y : Config I) (p : A x y≠0) : x i=y i := by
  have k := congrArg (fun B : Mat I => B x y) h
  change (A*Z i) x y=(Z i*A) x y at k
  rw [Z,mul_diagonal,diagonal_mul,mul_comm (spin _)] at k
  have e := mul_left_cancel₀ p k
  cases a : x i <;> cases b : y i <;> simp [a,b,spin] at e ⊢

theorem ZZ (i j : I) : Quiet (Z i) (Z j) := by
  unfold Quiet Z
  rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
  exact congrArg _ (funext fun _ => mul_comm _ _)

theorem ZP (i j : I) (ne : i≠j) : Quiet (Z i) (P j) := by
  unfold Quiet
  ext x y
  rw [right_P,left_P]
  have e : x=changeAt j y ↔ changeAt j x=y := flip_iff _ _ _
  simp [Z,diagonal_apply,e,change,ne]

theorem ZP_same (i : I) : Loud (Z i) (P i) := by
  have k : P i*Z i= -(Z i*P i) := by
    ext x y
    rw [Matrix.neg_apply,left_P,right_P]
    have e : x=changeAt i y ↔ changeAt i x=y := flip_iff _ _ _
    simp only [Z,diagonal_apply,e,change,ite_true]
    split <;> cases x i <;> norm_num [spin]
  have e : bracket (Z i) (P i)=(2:ℝ) • (Z i*P i) := by
    rw [bracket,k,sub_neg_eq_add,two_smul]
  rw [Loud,e]
  exact scalar_unit (by norm_num) ((Z_unit i).mul (P_unit i))

#print axioms Z_quiet
#print axioms ZP_same
end Contact154
