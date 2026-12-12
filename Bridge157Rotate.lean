import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Bridge157Block
import Bridge157Grow
open Finset Mirror150 Bridge155 Tile148
open scoped BigOperators Matrix
noncomputable section
namespace Bridge157
variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

def rot (R M : Sq X) := Rᵀ * M * R

theorem rot_mul {R : Sq X} (o : R * Rᵀ=1) (M N : Sq X) :
    rot R (M*N) = rot R M * rot R N := by
  unfold rot
  calc
    _ = (Rᵀ * M) * (R * Rᵀ) * (N * R) := by rw [o]; simp only [mul_one,mul_assoc]
    _ = _ := by simp only [mul_assoc]

theorem rot_blocks (R H : X → Sq (Line X n)) :
    rot (blocks R) (blocks H) = blocks (fun a => rot (R a) (H a)) := by
  rw [rot,blocks_tr,blocks_mul,blocks_mul]
  rfl

theorem rot_rot (R T M : Sq X) : rot (R*T) M = rot T (rot R M) := by
  simp only [rot,Matrix.transpose_mul,mul_assoc]

theorem rot_cut (R : X → Sq (Line X n)) (M : Sq (Line X (n+1))) (a b : X) :
    cut (rot (blocks R) M) a b = (R a)ᵀ * cut M a b * R b := by
  rw [rot,blocks_tr,cut_right,cut_left]

variable {I : Type*} [Fintype I] [DecidableEq I] {t : ℝ} {F : Finset (I×I)}
local notation "U" => Config I

theorem P_commute (t : ℝ) (c : U) (R : U → Sq (Line U n)) :
    P t c n * blocks R = blocks R * P t c n := by
  ext u v
  rw [P,Matrix.diagonal_mul,Matrix.mul_diagonal,blocks]
  split
  · rename_i e
    rw [e,mul_comm]
  · simp

theorem rot_P (t : ℝ) (c : U) {R : U → Sq (Line U n)}
    (o : ∀ a, R a * (R a)ᵀ=1) :
    rot (blocks R) (P t c n) = P t c n := by
  have ort : (blocks R)ᵀ * blocks R=1 := Matrix.mul_eq_one_comm.mp (blocks_ortho o)
  rw [rot,mul_assoc,P_commute,←mul_assoc,ort,one_mul]

def omega (t : ℝ) (F : Finset (I×I)) (R : U → Sq (Line U n)) := rot (blocks R) (G t F n)

def advance (t : ℝ) (c : U) (O : Sq (Line U (n+1))) (B : U → Sq (Line U n)) :=
  P t c n * O * blocks B * (O * P t c n)

theorem rotated_S (h : Ready t F) (c : U) {R : U → Sq (Line U n)}
    (o : ∀ a, R a * (R a)ᵀ=1) :
    rot (blocks R) (S t F c (n+1)) =
      advance t c (omega t F R) (fun a => rot (R a) (S t F a n)) := by
  rw [grow_S h,A_transpose,A]
  simp only [rot_mul (blocks_ortho o),rot_P t c o,rot_blocks,advance,omega]

theorem rotated_G (h : Ready t F) (x y : U) {R : U → Sq (Line U n)}
    (o : ∀ a, R a * (R a)ᵀ=1) :
    rot (blocks R) (cut (G t F (n+1)) x y) =
      joint t F x y • (P t x n * omega t F R * P t y n) := by
  have eq : cut (G t F (n+1)) x y = joint t F x y • (P t x n * G t F n * P t y n) := by
    ext u v
    exact grow_G h x y n u v
  have sm (a : ℝ) (R M : Sq (Line U (n+1))) : rot R (a • M) = a • rot R M := by
    rw [rot,rot,Matrix.mul_smul,Matrix.smul_mul]
  rw [eq,sm]
  simp only [rot_mul (blocks_ortho o),rot_P t x o,rot_P t y o,omega]

#print axioms rotated_S
#print axioms rotated_G
end Bridge157
