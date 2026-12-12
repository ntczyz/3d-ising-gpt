import Contact154
open Mirror150 Tile148 Pauli149 Finset Matrix
open scoped BigOperators
noncomputable section
namespace Contact154
variable {I : Type*} [DecidableEq I] [Fintype I]
variable {A B C D : Mat I} {t : ℝ}
theorem inverse_other (ht : t≠0) : V t * V t⁻¹ = (1 : Mat I) := by
  simpa only [inv_inv] using V_inverse (I:=I) t⁻¹ (inv_ne_zero ht)

theorem VP (t : ℝ) (i : I) : Quiet (V t) (P i) := by
  unfold Quiet
  ext x y
  rw [right_P,left_P,V]
  apply prod_congr rfl
  intro j _
  by_cases e : j=i
  · subst j
    rw [change,change,if_pos rfl,if_pos rfl]
    cases x i <;> cases y i <;> simp [edge,spin]
  · simp [change,e]

theorem VZ (ht : 0<t) (i : I) :
    V t * Z i = (Witness148.stay t • Z i - Witness148.flip t • (Z i*P i)) * V t := by
  ext x y
  rw [sub_mul,smul_mul_assoc,smul_mul_assoc,mul_assoc (Z i) (P i),Z,
    Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
    Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.diagonal_mul,left_P]
  let S := ∏ j ∈ univ.erase i, edge t (x j) (y j)
  have e : V t x y = S*edge t (x i) (y i) :=
    (prod_erase_mul _ (fun j => edge t (x j) (y j)) (mem_univ i)).symm
  have g : V t (changeAt i x) y = S*edge t (!(x i)) (y i) := by
    rw [V,Matrix.of_apply,←prod_erase_mul _ _ (mem_univ i),change,if_pos rfl]
    congr 1
    exact prod_congr rfl fun j hj => by rw [change,if_neg (mem_erase.mp hj).1]
  rw [e,g]
  generalize S = a
  cases x i <;> cases y i <;>
    norm_num [spin,edge,Witness148.stay,Witness148.flip] <;> field_simp <;> ring

theorem transport (e : D*C=1) (e' : C*D=1) (h : C*B=A*C) (M : Mat I) :
    bracket (D*M*C) B = D*bracket M A*C := by
  have k : B*D=D*A := by
    have f := congrArg (fun X : Mat I => D*X*D) h
    change D*(C*B)*D=D*(A*C)*D at f
    rw [←mul_assoc D C B,e,one_mul,←mul_assoc D A C,mul_assoc _ C D,e',mul_one] at f
    exact f
  unfold bracket
  rw [mul_assoc _ C B,h,←mul_assoc B,←mul_assoc B,k,mul_sub,sub_mul]
  simp only [mul_assoc]

def verticalPart (t : ℝ) (M : Mat I) := V t⁻¹*M*V t

theorem vertical_P (t : ℝ) {i : I} (a : Quiet A (P i)) :
    Quiet (verticalPart t A) (P i) := by
  unfold Quiet verticalPart
  have p := VP t i
  have q := VP t⁻¹ i
  unfold Quiet at p q a
  rw [mul_assoc _ (V t),p,←mul_assoc, mul_assoc _ A, a,←mul_assoc _ (P i),q]
  simp only [mul_assoc]

theorem vertical_bracket (ht : 0<t) {i : I} (a : Quiet A (Z i)) :
    bracket (verticalPart t A) (Z i) =
      V t⁻¹ * ((-Witness148.flip t) • (Z i * bracket A (P i))) * V t := by
  unfold verticalPart
  rw [transport (V_inverse t ht.ne') (inverse_other ht.ne') (VZ ht i)]
  congr 2
  unfold bracket
  have e := a
  unfold Quiet at e
  rw [mul_sub,sub_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
      ←mul_assoc A (Z i),e,neg_smul, mul_sub,smul_sub]
  simp only [mul_assoc]
  simp only [sub_eq_add_neg,neg_add_rev,neg_neg]
  abel

theorem vertical_Z (ht : 0<t) {i : I} (a : Quiet A (Z i)) (b : Quiet A (P i)) :
    Quiet (verticalPart t A) (Z i) := by
  have k := vertical_bracket ht a
  rw [show bracket A (P i)=0 from sub_eq_zero.mpr b] at k
  simp only [mul_zero,smul_zero,zero_mul] at k
  exact sub_eq_zero.mp k

theorem vertical_loud (ht : 0<t) (lt : t<1) {i : I} (a : Quiet A (Z i)) (b : Loud A (P i)) :
    Loud (verticalPart t A) (Z i) := by
  have p : 0<Witness148.flip t := div_pos (by nlinarith) (by positivity)
  have v : IsUnit (V t : Mat I) :=
    isUnit_iff_exists.mpr ⟨_,inverse_other ht.ne',V_inverse t ht.ne'⟩
  have d : IsUnit (V t⁻¹ : Mat I) :=
    isUnit_iff_exists.mpr ⟨_,V_inverse t ht.ne',inverse_other ht.ne'⟩
  rw [Loud,vertical_bracket ht a]
  exact (d.mul (scalar_unit (neg_ne_zero.mpr p.ne') ((Z_unit i).mul b))).mul v

#print axioms vertical_P
#print axioms vertical_Z
#print axioms vertical_loud
end Contact154
