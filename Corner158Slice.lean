import Corner157Flow
import Bridge157Block
import Bridge157Grow
open Finset Tile148 Mirror150 Bridge155 Corner155 Corner156 Corner157
open scoped Matrix BigOperators
noncomputable section
namespace Corner158Slice
variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {t : ℝ}
local notation "U" => Config I
local notation "L" => Line (Config I)

def mask (t : ℝ) (F : Finset (I×I)) (x y : U) (n : ℕ) : Sq (L n) :=
  fun u v => ∑ a,V t x a * V t y a * Pauli149.plane t F a *
    wire (Pauli149.plane t F) (V t) a u * wire (Pauli149.plane t F) (V t) a v

def times {X : Type*} (P C : Sq X) : Sq X := fun i j => P i j*C i j

theorem mask_pos (ht : 0<t) (lt : t<1) (F : Finset (I×I)) (x y : U) (u v : L n) :
    0<mask t F x y n u v := by
  have a := Bridge157.ready ht lt F
  apply sum_pos _ univ_nonempty
  intro i _
  exact mul_pos (mul_pos (mul_pos (mul_pos (a.v x i) (a.v y i)) (a.d i))
    (pos ht lt F i _ u)) (pos ht lt F i _ v)

theorem cut_formula (t : ℝ) (F : Finset (I×I)) (x y : U) (C : Sq (L n)) :
    Bridge157.cut (evolve t F C) x y =
      kernel (V t) n * times (mask t F x y n) C * (kernel (V t) n)ᵀ := by
  ext u v
  let D := Pauli149.plane t F
  change (kernel (V t) (n+1)*core D (V t) C*(kernel (V t) (n+1))ᵀ : Sq (L (n+1)))
    (Fin.cons x u) (Fin.cons y v)=_
  rw [mul_assoc,Matrix.mul_apply,line_sum]
  have q (a b : U) (r s : L n) :
      core D (V t) C (Fin.cons a r) (Fin.cons b s)=
      if a=b then D a*wire D (V t) a r * wire D (V t) b s * C r s else 0 := by
    simp [core]
  have h (a : U) (r : L n) :
      (core D (V t) C*(kernel (V t) (n+1))ᵀ : Sq (L (n+1))) (Fin.cons a r) (Fin.cons y v) =
      ∑ s,D a*wire D (V t) a r * wire D (V t) a s * C r s *
        (V t y a*kernel (V t) n v s) := by
    rw [Matrix.mul_apply,line_sum,sum_comm]
    simp only [q,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,Matrix.transpose_apply,
      Bridge157.kernel_cons]
  simp only [h,Bridge157.kernel_cons,mul_sum]
  rw [sum_comm,mul_assoc,Matrix.mul_apply]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,times,mask,sum_mul,mul_sum]
  refine sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => ?_))
  dsimp only [D]
  ring

#print axioms mask_pos
#print axioms cut_formula
end Corner158Slice
