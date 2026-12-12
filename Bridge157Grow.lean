import Bridge157
open Finset Tile148 Pauli149 Mirror150 Bridge155 Corner155 Corner156 Real
open scoped BigOperators Matrix
noncomputable section
namespace Bridge157
variable {I : Type*} [Fintype I] [DecidableEq I] {t : ℝ} {F : Finset (I×I)}
local notation "U" => Config I

theorem L_next (h : Ready t F) (c : U) (n : ℕ) :
    L t F c (n+1) = P t c n * Y t F n := by
  unfold L P Y
  rw [Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext u
  rw [wire_head,sqrt_mul (mul_pos (h.d _) (h.v _ _)).le,sqrt_mul (h.d _).le]
  ring

theorem core_blocks (h : Ready t F) (n : ℕ) :
    core (plane t F) (V t) (square (plane t F) (V t) n) =
      Y t F n * blocks (fun c => S t F c n) * Y t F n := by
  ext u v
  simp only [core,Y,blocks,S,L,Matrix.mul_diagonal,Matrix.diagonal_mul]
  split
  · rename_i e
    rw [e]
    have hd := sq_sqrt (h.d (v 0)).le
    have hl := sq_sqrt (h.w (v 0) (Fin.tail u)).le
    have hr := sq_sqrt (h.w (v 0) (Fin.tail v)).le
    ring_nf
    rw [hd,hl,hr]
    ring
  · simp

theorem G_symm (t : ℝ) (F : Finset (I×I)) (n : ℕ) : (G t F n)ᵀ=G t F n := by
  unfold G Y
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.diagonal_transpose,Flip155.kernel_sym,
    mul_assoc]

theorem A_transpose (t : ℝ) (F : Finset (I×I)) (c : U) (n : ℕ) :
    (A t F c n)ᵀ = G t F n * P t c n := by
  rw [A,Matrix.transpose_mul,G_symm,P,Matrix.diagonal_transpose]

theorem grow_S (h : Ready t F) (c : U) (n : ℕ) :
    S t F c (n+1) = A t F c n * blocks (fun a => S t F a n) * (A t F c n)ᵀ := by
  have k : L t F c (n+1)=Y t F n * P t c n := by
    have e := congrArg Matrix.transpose (L_next h c n)
    simpa only [L,P,Y,Matrix.transpose_mul,Matrix.diagonal_transpose] using e
  rw [S,grow_square,core_blocks h,Flip155.kernel_sym,A_transpose]
  conv_lhs =>
    enter [1,1]
    rw [L_next h]
  rw [k,A,G]
  simp only [mul_assoc]

theorem kernel_cons (t : ℝ) (a b : U) {n : ℕ} (u v : Line U n) :
    kernel (V t) (n+1) (Fin.cons a u) (Fin.cons b v) =
      V t a b * kernel (V t) n u v := by
  rw [kernel,Fin.prod_univ_succ]
  simp [kernel]

def joint (t : ℝ) (F : Finset (I×I)) (x y : U) :=
  sqrt (plane t F x) * V t x y * sqrt (plane t F y)

theorem grow_G (h : Ready t F) (x y : U) (n : ℕ) (u v : Line U (n+1)) :
    G t F (n+1) (Fin.cons x u) (Fin.cons y v) =
      joint t F x y * (P t x n * G t F n * P t y n) u v := by
  have p (z : U) (a : Line U (n+1)) :
      sqrt (wire (plane t F) (V t) z a) =
      sqrt (plane t F (a 0)) * sqrt (V t z (a 0)) *
        sqrt (wire (plane t F) (V t) (a 0) (Fin.tail a)) := by
    rw [wire_head,sqrt_mul (mul_pos (h.d _) (h.v _ _)).le,sqrt_mul (h.d _).le]
  simp only [G,P,Y,joint,Matrix.diagonal_mul,Matrix.mul_diagonal,Fin.cons_zero,Fin.tail_cons,
    kernel_cons,p]
  ring

#print axioms grow_S
#print axioms grow_G
end Bridge157
