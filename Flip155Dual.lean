import Flip155Core
open Finset Tile148 Pauli149 Mirror150 Bridge155 Corner155
open scoped BigOperators Matrix
noncomputable section
namespace Flip155
variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
local notation "U" => Config I

def rho (t : ℝ) (F : Finset (I×I)) (n : ℕ) :=
  t^(Fintype.card I*n*(n+1)) * (1-t^2)^(F.card*n^2) *
    ((1-t^2)/4)^(Fintype.card I*n*(n-1))

theorem rho_zero (t : ℝ) (F : Finset (I×I)) : rho t F 0=1 := by simp [rho]

theorem rho_step (t : ℝ) (F : Finset (I×I)) (n : ℕ) :
    rho t F (n+1) = (t^(Fintype.card I*(n+1)))^2 *
      (dPair t F * wirePair t F n^2 * rho t F n) := by
  let W := Fintype.card I
  have e1 : W*(n+1)*(n+1+1)=W*(n+1)*2+W*n*(n+1) := by ring
  have e2 : F.card*(n+1)^2=F.card+F.card*n*2+F.card*n^2 := by ring
  have e3 : W*(n+1)*(n+1-1)=W*n*2+W*n*(n-1) := by
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel,Nat.add_sub_cancel]
      ring
  unfold rho wirePair dPair vPair
  rw [e1,e2,e3]
  simp only [mul_pow,pow_add,pow_mul]
  ring

theorem sandwich {K C S B : Sq (Line U n)} {u v : ℝ}
    (h : K*S*K=u • S) (p : C*S*B=v • S) :
    (K*C*K)*S*(K*B*K)= (u^2*v) • S := by
  have eq : (K*C*K)*S*(K*B*K) = K*(C*(K*S*K)*B)*K := by simp only [mul_assoc]
  rw [eq,h,Matrix.mul_smul,Matrix.smul_mul,p,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul,h,smul_smul,smul_smul]
  congr 1
  ring

theorem paired_square (t : ℝ) (F : Finset (I×I)) (b : U)
    (hb : ∀ e∈F,b e.1≠b e.2) (n : ℕ) :
    Paired (square (plane t F) (V t) n) b (rho t F n) := by
  induction n generalizing b with
  | zero =>
    unfold Paired
    rw [rho_zero,one_smul]
    ext u v
    have one (x y : Line U 0) : square (plane t F) (V t) 0 x y=1 := rect_zero _ _ _ _
    have eq (x y : Line U 0) : x=y := funext (fun i => Fin.elim0 i)
    rw [Matrix.mul_apply,sum_eq_single u]
    · rw [Matrix.mul_diagonal,twist,one,one,Matrix.diagonal_apply,if_pos (eq _ _)]
      ring
    · intro i _ h;exact (h (eq _ _)).elim
    intro e;exact (e (mem_univ _)).elim
  | succ n ih =>
    have c := paired_core t F b hb (ih (opp b) (opp_edge _ _ hb))
    unfold Paired at c ⊢
    rw [grow_square,kernel_sym,twist_mul,twist_mul,kernel_fix,rho_step]
    exact sandwich (kernel_signed t _) c

theorem duality (t : ℝ) (F : Finset (I×I)) (b : U)
    (hb : ∀ e∈F,b e.1≠b e.2) (n : ℕ) :
    square (plane t F) (V t) n * Matrix.diagonal sign *
      twist b (square (plane t F) (V t) n) = rho t F n • Matrix.diagonal sign :=
  paired_square t F b hb n

#print axioms rho_step
#print axioms sandwich
#print axioms duality
end Flip155
