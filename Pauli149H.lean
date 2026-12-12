import Pauli149
open scoped BigOperators Matrix
namespace Pauli149
open Finset Tile148 Diagonal148
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def pair (x : Config I) (e : I × I) := spin (x e.1)*spin (x e.2)
def plane (t : ℝ) (E : Finset (I × I)) (x : Config I) :=
  ∏ e ∈ E, (1+t*pair x e)
def cut (F : Config I) (E : Finset (I × I)) := E.filter (fun e => F e.1 ≠ F e.2)

theorem spin_sq (x : Bool) : spin x^2 = 1 := by cases x <;> norm_num [spin]
theorem pair_sq (x : Config I) (e : I × I) : pair x e ^ 2=1 := by
  rw [pair, mul_pow, spin_sq, spin_sq, one_mul]

theorem plane_ne (t : ℝ) (ht : 0<t) (lt : t<1) (E : Finset (I × I))
    (x : Config I) : plane t E x ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro e _
  unfold pair
  cases x e.1 <;> cases x e.2 <;> norm_num [spin] <;> linarith

theorem flip_pair (x F : Config I) (e : I × I) :
    pair (Tile148.flip F x) e = if F e.1 ≠ F e.2 then -pair x e else pair x e := by
  have sign (u : Bool) : spin (!u) = -spin u := by cases u <;> norm_num [spin]
  cases h : F e.1 <;> cases k : F e.2 <;> simp [pair, Tile148.flip,h,k,sign]

theorem crossed_edge (t a : ℝ) (ht : 0<t) (lt : t<1) (ha : a^2=1) :
    1+t*(-a) = (1+t*a)*((-Witness148.edge t)*a + Witness148.unused t) := by
  have ne : 1-t^2 ≠ 0 := by nlinarith
  rw [show -Witness148.edge t * a + Witness148.unused t =
      (1+t^2-2*t*a)/(1-t^2) by
      unfold Witness148.edge Witness148.unused; field_simp; ring,
      ←mul_div_assoc, horizontal_flip t a ha, mul_div_cancel_right₀ _ ne]
  ring

theorem divided (t : ℝ) (ht : 0<t) (lt : t<1) (E : Finset (I × I)) (x F : Config I) :
    (plane t E x)⁻¹ * plane t E (Tile148.flip F x) =
       ∏ e ∈ cut F E, ((-Witness148.edge t)*pair x e + Witness148.unused t) := by
  apply mul_left_cancel₀ (plane_ne t ht lt E x)
  rw [← mul_assoc,mul_inv_cancel (plane_ne t ht lt E x),one_mul]
  unfold plane cut
  rw [prod_filter, ←prod_mul_distrib]
  refine prod_congr rfl ?_
  intro e _
  rw [flip_pair]
  split
  · exact crossed_edge _ _ ht lt (pair_sq x e)
  · ring

theorem chi_list (S : Finset I) (es : List (I × I)) (x : Config I) :
    chi (fire S es) x = (es.map (pair x)).prod * chi S x := by
  induction es generalizing S with
  | nil => simp [fire]
  | cons e es ih =>
    rcases e with ⟨i,j⟩
    rw [fire,ih,List.map_cons,List.prod_cons]
    unfold chi
    rw [toggle_color _ (fun i => spin_sq (x i)), toggle_color _ (fun i => spin_sq (x i))]
    simp only [pair]
    ring

theorem chi_set (S : Finset I) (A : Finset (I × I)) (x : Config I) :
    chi (fire S A.toList) x = (∏ e ∈ A, pair x e) * chi S x := by
  rw [chi_list, ←List.prod_toFinset (pair x) A.nodup_toList]
  simp

def horizontalWeight (t : ℝ) (C A : Finset (I × I)) :=
  Witness148.unused t ^ (C \ A).card * (-Witness148.edge t)^A.card

theorem horizontal (t : ℝ) (ht : 0<t) (lt : t<1) (E : Finset (I × I))
    (S : Finset I) (F : Config I) :
    Matrix.diagonal (fun x => (plane t E x)⁻¹) * word S F * Matrix.diagonal (plane t E) =
      ∑ A ∈ (cut F E).powerset, horizontalWeight t (cut F E) A • word (fire S A.toList) F := by
  ext x y
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.sum_apply]
  by_cases h : Tile148.flip F x=y
  · subst y
    simp only [word,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,ite_true]
    rw [mul_right_comm, divided t ht lt,
      prod_add (fun e => (-Witness148.edge t)*pair x e) (fun _ => Witness148.unused t),sum_mul]
    apply sum_congr rfl
    intro A _
    rw [chi_set,prod_mul_distrib,prod_const,prod_const]
    unfold horizontalWeight
    ring
  · simp [word,h]

def forward (t : ℝ) (E : Finset (I × I)) : Mat I := V t * Matrix.diagonal (plane t E)
def back (t : ℝ) (E : Finset (I × I)) : Mat I :=
  Matrix.diagonal (fun x => (plane t E x)⁻¹) * V t⁻¹

theorem back_forward (t : ℝ) (ht : 0<t) (lt : t<1) (E : Finset (I × I)) :
    back t E * forward t E = 1 :=
  full_inverse t ht.ne' (plane t E) (plane_ne t ht lt E)

theorem step (t : ℝ) (ht : 0<t) (lt : t<1) (E : Finset (I × I))
    (S : Finset I) (F : Config I) :
    back t E * word S F * forward t E =
      ∑ G ∈ S.powerset, ∑ A ∈ (cut (turn F G) E).powerset,
        (verticalWeight t S G * horizontalWeight t (cut (turn F G) E) A) •
          word (fire S A.toList) (turn F G) := by
  rw [back,forward, mul_assoc, mul_assoc, ←mul_assoc (word S F),
    ←mul_assoc (V t⁻¹), vertical t ht.ne', ←mul_assoc, Matrix.mul_sum,Matrix.sum_mul]
  apply sum_congr rfl
  intro G _
  rw [Matrix.mul_smul,Matrix.smul_mul,horizontal t ht lt,Finset.smul_sum]
  simp only [smul_smul]

#print axioms divided
#print axioms chi_set
#print axioms horizontal
#print axioms back_forward
#print axioms step
end
end Pauli149
