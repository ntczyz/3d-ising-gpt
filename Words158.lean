import Corner157Local
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
open Matrix Mirror150
open scoped Matrix BigOperators
noncomputable section
namespace Words158
variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def tau (H F : Sq X) := (1-F*H).det
def resol (H F : Sq X) := H*(1-F*H)⁻¹
def Works (H F R : Sq X) := R*(1-F*H)=H

theorem solve {H F : Sq X} (p : tau H F ≠ 0) : Works H F (resol H F) := by
  rw [Works,resol,mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr p),mul_one]

theorem exchange (A : Matrix X Y ℝ) (B : Matrix Y X ℝ) :
    (1-A*B).det=(1-B*A).det := by
  have e : fromBlocks (1:Sq X) A 0 (1:Sq Y) * fromBlocks (1-A*B) 0 B 1 =
      fromBlocks (1:Sq X) 0 B (1:Sq Y) * fromBlocks 1 A 0 (1-B*A) := by
    simp only [fromBlocks_multiply,Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,
      add_zero,zero_add,sub_add_cancel,add_sub_cancel]
  have d := congrArg det e
  simpa only [Matrix.det_mul,det_fromBlocks_zero₂₁,det_fromBlocks_zero₁₂,det_one,
    one_mul,mul_one] using d

theorem update {H F R : Sq X} (k : Works H F R) (G : Sq X) :
    tau H (F+G)=tau H F*tau R G := by
  have e : 1-(F+G)*H=(1-G*R)*(1-F*H) := by
    rw [sub_mul,Matrix.one_mul,mul_assoc G R _,show R*(1-F*H)=H from k,
      add_mul,sub_add_eq_sub_sub]
  rw [tau,e,Matrix.det_mul,mul_comm]
  rfl

theorem dressed_works (L : Sq X) {H F R : Sq X} (k : Works H (L*F*L) R) :
    Works (L*H*L) F (L*R*L) := by
  have b : L*(1-F*(L*H*L))=(1-L*F*L*H)*L := by
    simp only [mul_sub,sub_mul,Matrix.mul_one,Matrix.one_mul,mul_assoc]
  rw [Works,mul_assoc _ L _,b,←mul_assoc (L*R),mul_assoc L R _,show R*(1-L*F*L*H)=H from k]

theorem dressed_tau (H L F : Sq X) : tau (L*H*L) F = tau H (L*F*L) := by
  rw [tau,←mul_assoc,exchange,tau]
  simp only [mul_assoc]

def block (P Q : Sq X) : Sq (X ⊕ X) := fromBlocks P 0 0 Q

def mix (r s : ℝ) : Sq (X ⊕ X) :=
  fromBlocks (r • (1:Sq X)) (s • (1:Sq X)) (s • (1:Sq X)) (r • (1:Sq X))

theorem block_mul (P Q A B : Sq X) : block P Q * block A B = block (P*A) (Q*B) := by
  simp [block,fromBlocks_multiply]

theorem block_sub (P Q : Sq X) : 1-block P Q=block (1-P) (1-Q) := by
  ext (i|i) (j|j) <;> simp [block,Matrix.one_apply]

theorem block_tau (P Q F G : Sq X) : tau (block P Q) (block F G) = tau P F*tau Q G := by
  rw [tau,block_mul,block_sub,block,det_fromBlocks_zero₂₁]; rfl

theorem block_works {P Q F G A B : Sq X} (a : Works P F A) (b : Works Q G B) :
    Works (block P Q) (block F G) (block A B) := by
  rw [Works,block_mul,block_sub,block_mul,show A*(1-F*P)=P from a,
    show B*(1-G*Q)=Q from b]

theorem sign_cancel (r s : ℝ) (F : Sq X) :
    mix r s * block F (-F) * mix r s =
      block ((r^2-s^2) • F) ((s^2-r^2) • F) := by
  simp only [mix,block,fromBlocks_multiply,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.one_mul,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,smul_smul,smul_neg,
    sub_smul,sq,sub_eq_add_neg,neg_smul]
  simp only [mul_comm s r,neg_add_self,add_neg_self]
  simp only [add_smul,neg_smul,add_comm (-((r*r) • F))]

#print axioms exchange
#print axioms update
#print axioms dressed_works
#print axioms sign_cancel
end Words158
