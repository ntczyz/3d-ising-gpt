import Corner157Neighbor
import Bridge157Flip
import Bridge155Rank
open Finset Tile148 Mirror150 Bridge155 Corner155 Corner156 Flip155
open scoped Matrix BigOperators
noncomputable section
namespace Corner157
variable {X I : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
variable {t : ℝ} {n : ℕ}
local notation "U" => Config I
local notation "R" => Line (Config I) n

theorem mirror_inv (g : X → X) (e : Function.Involutive g) (A : Sq X) (u : IsUnit A)
    (p : ∀ x y,A (g x) (g y)=A x y) (x y : X) : A⁻¹ (g x) (g y)=A⁻¹ x y := by
  let B : Sq X := fun i j => A⁻¹ (g i) (g j)
  have f : A*B=1 := by
    ext i j
    have k := congrArg (fun M : Sq X => M (g i) (g j))
      (Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det _).mp u))
    simp only [Matrix.mul_apply,Matrix.one_apply,e.injective.eq_iff] at k
    rw [Matrix.mul_apply,Matrix.one_apply,←k]
    exact Fintype.sum_equiv (Equiv.ofBijective g e.bijective) _ _
      (fun a => by change _ = A (g i) (g a)*A⁻¹ (g a) (g j); rw [p])
  exact congrArg (fun M : Sq X => M x y) (Matrix.inv_eq_right_inv f).symm

theorem masked {A : Sq X} (u : IsUnit A) (w : X → ℝ) (p : ∀ x,0<w x)
    (s : ℝ) (x y : X) :
    fold (Matrix.diagonal w * A) s x y * w y =
      (w x*w y)*A x y + s*A⁻¹ x y := by
  let D := Matrix.diagonal w
  have f : IsUnit (D*A).det := by
    rw [Matrix.det_mul,show D=Matrix.diagonal w from rfl,Matrix.det_diagonal]
    exact IsUnit.mul (isUnit_iff_ne_zero.mpr (prod_pos (fun i _ => p i)).ne')
      ((Matrix.isUnit_iff_isUnit_det _).mp u)
  have k : A⁻¹ = (D*A)⁻¹ * D := by
    apply Matrix.inv_eq_left_inv
    rw [mul_assoc,Matrix.nonsing_inv_mul _ f]
  have b : A⁻¹ x y=(D*A)⁻¹ x y*w y := by rw [k,Matrix.mul_diagonal]
  rw [Corner156.fold,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_mul,b]
  dsimp only [D]
  rw [add_mul,mul_right_comm (w x) (A x y),mul_assoc s]

theorem square_unit (ht : 0<t) (lt : t<1) (F : Finset (I×I)) (n : ℕ) :
    IsUnit (square (Pauli149.plane t F) (V t) n) :=
  Matrix.mulVec_injective_iff_isUnit.mp (square_injective ht lt F n)

theorem pos (ht : 0<t) (lt : t<1) (F : Finset (I×I)) (c : U) (n : ℕ)
    (u : Line U n) : 0<weight t F c n u := by
  have h := Bridge157.ready ht lt F
  unfold weight wire
  exact prod_pos (fun i _ => mul_pos (h.d (u i)) (h.v (before c u i) (u i)))

theorem masked_corner (ht : 0<t) (lt : t<1) (F : Finset (I×I)) (c : U)
    (s : ℝ) (u v : R) :
    fold (dressed t F c n) s u v * weight t F c n v -
      fold (dressed t F c n) s (Bridge157.neg u) (Bridge157.neg v) *
        weight t F c n (Bridge157.neg v) =
    (weight t F c n u * weight t F c n v -
      weight t F c n (Bridge157.neg u) * weight t F c n (Bridge157.neg v)) *
        square (Pauli149.plane t F) (V t) n u v := by
  have h := square_unit ht lt F n
  have k := masked h (weight t F c n) (pos ht lt F c n) s
  have f := Bridge157.square_neg t F n
  rw [as_product,k,k,mirror_inv Bridge157.neg Bridge157.neg_neg _ h f,f,add_sub_add_right_eq_sub,sub_mul]

#print axioms mirror_inv
#print axioms masked
#print axioms masked_corner
end Corner157
