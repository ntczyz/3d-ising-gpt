import Bridge155Flip
open Finset Matrix Bridge155 Mirror150
open scoped BigOperators
noncomputable section
namespace Corner155
variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

def kernel (V : X → X → ℝ) (n : ℕ) : Sq (Line X n) :=
  fun u v => ∏ i,V (u i) (v i)
def wire (D : X → ℝ) (V : X → X → ℝ) (x : X) (a : Line X n) :=
  ∏ i,D (a i)*V (before x a i) (a i)
def core (D : X → ℝ) (V : X → X → ℝ) (C : Sq (Line X n)) : Sq (Line X (n+1)) :=
  fun a b => if a 0=b 0 then
    D (a 0) * wire D V (a 0) (Fin.tail a) * wire D V (b 0) (Fin.tail b) *
      C (Fin.tail a) (Fin.tail b)
    else 0

theorem row_ends (D : X → ℝ) (V : X → X → ℝ) (u : Line X (n+1))
    (x y : X) (a : Line X n) :
    row D V u y (Fin.cons x a)=
      D x*V y x*kernel V (n+1) u (Fin.cons x a)*wire D V x a := by
  rw [Bridge155.row,kernel,Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,before_zero,before_cons,Fin.cons_succ,wire,prod_mul_distrib]
  ring

theorem row_kernel (D : X → ℝ) (V : X → X → ℝ) (u : Line X n)
    (x : X) (a : Line X n) :
    row D V u x a=kernel V n u a*wire D V x a := by
  simp only [Bridge155.row,kernel,wire,prod_mul_distrib]
  ring

theorem grow_square (D : X → ℝ) (V : X → X → ℝ) (n : ℕ) :
    square D V (n+1) =
      kernel V (n+1) * core D V (square D V n) * (kernel V (n+1))ᵀ := by
  ext u v
  rw [mul_assoc,Matrix.mul_apply,line_sum]
  change rect D V u v = _
  rw [rect_cons,line_sum]
  refine sum_congr rfl (fun x _ => sum_congr rfl (fun a _ => ?_))
  rw [row_ends,rect_swap,rect_cons,Matrix.mul_apply,line_sum]
  have h (y : X) (b : Line X n) :
      core D V (square D V n) (Fin.cons x a) (Fin.cons y b) =
      if x=y then D x*wire D V x a*wire D V y b*rect D V a b else 0 := by
    simp [core,square]
  simp only [h,ite_mul,zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true,Matrix.transpose_apply,mul_sum,Fin.cons_zero,Fin.tail_cons]
  apply sum_congr rfl
  intro b _
  rw [row_kernel D V (Fin.tail v) x b,rect_swap D V b a]
  have k : kernel V (n+1) v (Fin.cons x b)=V (v 0) x*kernel V n (Fin.tail v) b := by
    rw [kernel,Fin.prod_univ_succ]
    simp [kernel,Fin.tail]
  rw [k]
  ring

#print axioms grow_square
end Corner155
