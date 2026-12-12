import Vertical154
open Mirror150 Tile148 Pauli149 Finset Matrix
open scoped BigOperators
noncomputable section
namespace Contact154
variable {I : Type*} [DecidableEq I] [Fintype I]
variable {A : Mat I} {t : ℝ} {E : Finset (I × I)}
def gates (E : Finset (I × I)) (i : I) := cut (mask {i}) E
def amp (t : ℝ) (e : I × I) (x : Config I) :=
  Witness148.edge t * pair x e + Witness148.unused t
def field (t : ℝ) (R : Finset (I × I)) (x : Config I) := ∏ e ∈ R, amp t e x
def scale (t : ℝ) (E : Finset (I × I)) := diagonal (plane t E)
def undo (t : ℝ) (E : Finset (I × I)) := diagonal (fun x => (plane t E x)⁻¹)
def horizontalPart (t : ℝ) (E : Finset (I × I)) (A : Mat I) := undo t E * A * scale t E

theorem ratio_exact (ht : 0<t) (lt : t<1) (E : Finset (I × I)) (i : I) (x : Config I) :
    field t (gates E i) x = (plane t E (changeAt i x))⁻¹ * plane t E x := by
  have k := divided _ ht lt E (changeAt i x) (mask {i})
  rw [show Tile148.flip (mask {i}) (changeAt i x)=x from change_twice i x] at k
  refine Eq.trans ?_ k.symm
  refine prod_congr rfl fun e he => ?_
  have d := (mem_filter.mp he).2
  rw [changeAt,flip_pair,if_pos d,neg_mul_neg]
  rfl

theorem undo_scale (ht : 0<t) (lt : t<1) (E : Finset (I × I)) :
    undo t E * scale t E=1 := by
  rw [undo,scale,diagonal_mul_diagonal]
  simp [plane_ne t ht lt]

theorem scale_undo (ht : 0<t) (lt : t<1) (E : Finset (I × I)) :
    scale t E * undo t E=1 := by
  rw [scale,undo,diagonal_mul_diagonal]
  simp [plane_ne t ht lt]

theorem field_unit (ht : 0<t) (lt : t<1) (E : Finset (I × I)) (i : I)
    (S : Finset (I × I)) (h : S ⊆ gates E i) : IsUnit (diagonal (field t S)) := by
  apply diag_unit
  intro x
  have e : field t (gates E i) x≠0 := by
    rw [ratio_exact ht lt]
    exact mul_ne_zero (inv_ne_zero (plane_ne _ ht lt _ _)) (plane_ne _ ht lt _ _)
  unfold field at *
  rw [←prod_sdiff h] at e
  exact right_ne_zero_of_mul e

theorem scale_flip (ht : 0<t) (lt : t<1) (E : Finset (I × I)) (i : I) :
    scale t E*P i = (diagonal (field t (gates E i))*P i)*scale t E := by
  ext x y
  rw [scale,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.diagonal_mul,ratio_exact ht lt]
  by_cases f : changeAt i x=y
  · subst y
    rw [show P i x (changeAt i x)=1 by simp [P],mul_one,mul_one]
    have b := plane_ne _ ht lt E (changeAt i x)
    field_simp
  · simp [P,f]

def Silent (A : Mat I) (S : Finset (I × I)) :=
  ∀ e ∈ S, Quiet A (Z e.1) ∧ Quiet A (Z e.2)

theorem field_quiet (t : ℝ) (S : Finset (I × I)) (a : Silent A S) :
    Quiet A (diagonal (field t S)) := by
  unfold Quiet
  ext x y
  rw [mul_diagonal,diagonal_mul]
  by_cases e : A x y=0
  · simp [e]
  have eq : field t S x=field t S y := by
    refine prod_congr rfl fun j hj => ?_
    rw [amp,amp,pair,pair,Z_quiet A _ (a j hj).1 x y e,Z_quiet A _ (a j hj).2 x y e]
  rw [eq,mul_comm]

theorem horizontal_Z (t : ℝ) (E : Finset (I × I)) {i : I} (p : Quiet A (Z i)) :
    Quiet (horizontalPart t E A) (Z i) := by
  have e (d : Config I → ℝ) : diagonal d * Z i=Z i*diagonal d := by
    rw [Z,diagonal_mul_diagonal,diagonal_mul_diagonal]
    exact congrArg _ (funext fun _ => mul_comm _ _)
  unfold Quiet horizontalPart scale undo
  unfold Quiet at p
  rw [mul_assoc _ (diagonal (plane t E)),e _,←mul_assoc,mul_assoc _ A,p,
    ←mul_assoc _ (Z i),e _]
  simp only [mul_assoc]

theorem horizontal_P (ht : 0<t) (lt : t<1) (E : Finset (I × I)) {i : I}
    (p : Quiet A (P i)) (a : Silent A (gates E i)) :
    Quiet (horizontalPart t E A) (P i) := by
  have e := field_quiet t _ a
  unfold Quiet at p e
  apply sub_eq_zero.mp
  change bracket (horizontalPart t E A) (P i)=0
  rw [horizontalPart,transport (undo_scale ht lt E) (scale_undo ht lt E) (scale_flip ht lt E i)]
  have z : bracket A (diagonal (field t (gates E i))*P i)=0 := by
    rw [bracket,←mul_assoc,e,mul_assoc,p,←mul_assoc,sub_self]
  rw [z,mul_zero,zero_mul]

#print axioms field_unit
#print axioms scale_flip
#print axioms horizontal_Z
#print axioms horizontal_P
end Contact154
