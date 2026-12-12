import Corner157Local
import Corner157Mask
open Finset Tile148 Mirror150 Bridge155 Corner155 Corner156 Flip155
open scoped Matrix BigOperators
noncomputable section
namespace Corner157
variable {I : Type*} [Fintype I] [DecidableEq I] {t : ℝ} {n : ℕ}
local notation "U" => Config I
local notation "L" => Line (Config I)

def delta (t : ℝ) (F : Finset (I×I)) (c : U) (u v : L n) :=
  weight t F c n u*weight t F c n v -
    weight t F c n (Bridge157.neg u)*weight t F c n (Bridge157.neg v)

def extract (t : ℝ) (F : Finset (I×I)) (c : U) (Z : Sq (L n)) (u v : L n) :=
  (Z u v * weight t F c n v -
    Z (Bridge157.neg u) (Bridge157.neg v)*weight t F c n (Bridge157.neg v)) /
    delta t F c u v

theorem head_form (t : ℝ) (F : Finset (I×I)) (c x : U) (u : L n) :
    weight t F c (n+1) (Fin.cons x u) =
    V t c x * (Pauli149.plane t F x * weight t F x n u) := by
  rw [weight,wire_cons,weight,mul_comm (Pauli149.plane t F x),mul_assoc]

theorem reversed (t : ℝ) (F : Finset (I×I)) (c : U) (u : L n) :
    weight t F c n (Bridge157.neg u)=weight t F (opp c) n u := by
  simpa only [weight,opp_opp] using Bridge157.wire_neg t F (opp c) u

theorem can_read (ht : 0<t) (lt : t<1) (F : Finset (I×I)) {c x y : U} (u v : L n)
    (z : visible t c x y) :
    delta t F c (Fin.cons x u) (Fin.cons y v) ≠ 0 := by
  rw [delta,reversed,reversed,head_form,head_form,head_form,head_form,
    mul_mul_mul_comm (V t c x),mul_mul_mul_comm (V t (opp c) x),←sub_mul]
  have a (w : U) (p : L n) := mul_pos ((Bridge157.ready ht lt F).d w) (pos ht lt F w n p)
  exact mul_ne_zero (sub_ne_zero.mpr z) (mul_pos (a _ _) (a _ _)).ne'

theorem readable (ht : 0<t) (lt : t<1) (F : Finset (I×I)) {c x y : U}
    (s : ℝ) (u v : L n) (z : visible t c x y) :
    extract t F c (Corner156.fold (dressed t F c (n+1)) s) (Fin.cons x u) (Fin.cons y v) =
      atHeads t F u v x y := by
  rw [extract,masked_corner ht lt]
  exact mul_div_cancel_left₀ _ (can_read ht lt F u v z)

#print axioms can_read
#print axioms readable
end Corner157
