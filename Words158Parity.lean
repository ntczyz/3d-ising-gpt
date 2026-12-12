import Words158
open Matrix Mirror150 Finset Tile148 Pauli149 Bridge155 Corner155 Flip155
open scoped Matrix BigOperators
noncomputable section
namespace Words158
variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
variable {n : ℕ}
local notation "U" => Config I

def branch (D : X → ℝ) (B : X → X → ℝ) (H : Sq (Line X n)) (x : X) :=
  D x • (Matrix.diagonal (wire D B x)*H*Matrix.diagonal (wire D B x))

theorem core_decompose (D : X → ℝ) (B : X → X → ℝ) (H : Sq (Line X n))
    (w : Line X (n+1) → ℝ) :
    tau (core D B H) (Matrix.diagonal w) =
      ∏ x,tau (branch D B H x) (Matrix.diagonal (fun a => w (Fin.cons x a))) := by
  let e := (Equiv.prodComm (Line X n) X).trans (Bridge155.split X n)
  let M (x : X) := 1-Matrix.diagonal (fun a => w (Fin.cons x a))*branch D B H x
  have q : (1-Matrix.diagonal w*core D B H).submatrix e e=Matrix.blockDiagonal M := by
    ext ⟨a,x⟩ ⟨b,y⟩
    rw [Matrix.submatrix_apply,Matrix.sub_apply,Matrix.one_apply,Matrix.diagonal_mul,
      Matrix.blockDiagonal_apply']
    simp only [Equiv.apply_eq_iff_eq,Prod.mk.injEq]
    change (if a=b ∧ x=y then (1:ℝ) else 0) - w (Fin.cons x a) *
        core D B H (Fin.cons x a) (Fin.cons y b)=_
    by_cases g : x=y
    · subst y
      simp [M,Matrix.sub_apply,Matrix.one_apply,Matrix.diagonal_mul,branch,
        Matrix.smul_apply,Matrix.mul_diagonal,core]
      ring
    · simp [g,core]
  rw [tau,←Matrix.det_submatrix_equiv_self e,q,Matrix.det_blockDiagonal]
  rfl

theorem branch_reduce (D : X → ℝ) (B : X → X → ℝ) (H : Sq (Line X n))
    (x : X) (w : Line X n → ℝ) :
    tau (branch D B H x) (Matrix.diagonal w) =
    tau H (Matrix.diagonal fun a => D x*w a*(wire D B x a)^2) := by
  rw [branch,tau,Matrix.mul_smul,←Matrix.smul_mul,←mul_assoc,exchange,tau]
  congr 2
  ext i j
  simp only [Matrix.diagonal_mul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]
  ring

theorem parity (t z : ℝ) (F : Finset (I×I)) (n : ℕ) :
    tau (square (plane t F) (V t) (n+1)) (z • Matrix.diagonal sign) =
    ∏ x,tau (square (plane t F) (V t) n) (Matrix.diagonal fun a =>
      z*t^(Fintype.card I*(n+1))*Tile148.parity x*plane t F x*
        sign a*(wire (plane t F) (V t) x a)^2) := by
  rw [grow_square,kernel_sym,dressed_tau,Matrix.mul_smul,Matrix.smul_mul,kernel_signed,
    smul_smul]
  have d (u : ℝ) : u • (Matrix.diagonal (sign (I:=I) (n:=n+1))) =
      Matrix.diagonal (fun x => u*sign x) := by
    ext i j
    simp [Matrix.diagonal_apply,mul_ite]
  rw [d,core_decompose]
  refine prod_congr rfl (fun x _ => ?_)
  rw [branch_reduce]
  congr 2
  apply congrArg Matrix.diagonal
  funext a
  rw [sign_cons]
  ring

#print axioms core_decompose
#print axioms branch_reduce
#print axioms parity
end Words158
