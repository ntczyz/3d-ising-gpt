import Horizontal154
open Mirror150 Tile148 Pauli149 Finset Matrix
open scoped BigOperators
noncomputable section
namespace Contact154
variable {I : Type*} [DecidableEq I] [Fintype I]
variable {A : Mat I} {i j : I} {t : ℝ} {E : Finset (I × I)}

theorem single_bracket (t : ℝ) (q : Quiet A (Z i)) (j : I) :
    bracket A (diagonal (amp t (j,i))) =
      Witness148.edge t • (bracket A (Z j)*Z i) := by
  have e : diagonal (amp t (j,i)) =
      Witness148.edge t • (Z j*Z i) + Witness148.unused t • (1 : Mat I) := by
    ext x y
    by_cases f : x=y
    · subst y
      simp [Z,amp,pair,diagonal_mul_diagonal]
    · simp [Z,amp,pair,diagonal_mul_diagonal,f,diagonal_apply_ne,Matrix.one_apply_ne]
  unfold Quiet at q
  rw [e,bracket,mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
    mul_one,one_mul,add_sub_add_right_eq_sub,bracket,sub_mul,smul_sub,
    mul_assoc (Z j) A,q]
  simp only [mul_assoc]

theorem loud_link (ht : 0<t) (lt : t<1) (q : Quiet A (Z i)) (p : Quiet A (P i))
    (f : (j,i) ∈ gates E i) (a : Silent A ((gates E i).erase (j,i))) (b : Loud A (Z j)) :
    Loud (horizontalPart t E A) (P i) := by
  let S := (gates E i).erase (j,i)
  let B := diagonal (field t S)
  let C := diagonal (amp t (j,i))
  have u : IsUnit B := field_unit ht lt E i S (erase_subset _ _)
  have ub : Quiet A B := field_quiet t _ a
  have vp : 0<Witness148.edge t := div_pos (by positivity) (by nlinarith)
  have unit : IsUnit (bracket A C) := by
    rw [show C=diagonal (amp t (j,i)) from rfl,single_bracket t q]
    exact scalar_unit vp.ne' (IsUnit.mul b (Z_unit _))
  have split : diagonal (field t (gates E i))=B*C := by
    dsimp only [B,C]
    rw [diagonal_mul_diagonal]
    exact congrArg _ (funext fun x => (prod_erase_mul _ (fun e => amp t e x) f).symm)
  have eq : bracket A (diagonal (field t (gates E i))*P i) = B*bracket A C*P i := by
    unfold Quiet at p ub
    rw [split,bracket,bracket,mul_sub,sub_mul]
    simp only [←mul_assoc,ub]
    simp only [mul_assoc,p]
  have us : IsUnit (scale t E) := diag_unit _ (plane_ne _ ht lt _)
  have uu : IsUnit (undo t E) := diag_unit _ (fun x => inv_ne_zero (plane_ne _ ht lt E x))
  rw [Loud,horizontalPart,transport (undo_scale ht lt E) (scale_undo ht lt E)
    (scale_flip ht lt E i),eq]
  exact (uu.mul ((u.mul unit).mul (P_unit i))).mul us

def evolve (t : ℝ) (E : Finset (I × I)) (A : Mat I) :=
  horizontalPart t E (verticalPart t A)

theorem conjugate (t : ℝ) (E : Finset (I × I)) (A : Mat I) :
    evolve t E A=back t E*A*forward t E := by
  simp only [evolve,horizontalPart,verticalPart,scale,undo,back,forward,mul_assoc]

theorem transfer_loud (ht : 0<t) (lt : t<1) (z : Quiet A (Z i)) (p : Quiet A (P i))
    (f : (j,i) ∈ gates E i) (a : Silent (verticalPart t A) ((gates E i).erase (j,i)))
    (q : Quiet A (Z j)) (b : Loud A (P j)) :
    Loud (evolve t E A) (P i) :=
  loud_link ht lt (vertical_Z ht z p) (vertical_P t p) f a (vertical_loud ht lt q b)

#print axioms single_bracket
#print axioms loud_link
#print axioms transfer_loud
end Contact154
