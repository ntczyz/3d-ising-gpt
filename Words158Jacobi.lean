import Words158
open Matrix Mirror150 Finset
open scoped Matrix BigOperators
noncomputable section
namespace Words158
variable {X : Type*} [Fintype X] [DecidableEq X]

def pin (i : X) (a : ℝ) : Sq X := Matrix.diagonal (fun j => if i=j then a else 0)
def shiftTwo (H F : Sq X) (i j : X) (a b : ℝ) :=
  tau H (F+(pin i a + pin j b))
def shiftOne (H F : Sq X) (i : X) (a : ℝ) := tau H (F+pin i a)

theorem row_pin (R : Sq X) (i x y : X) (a : ℝ) :
    (pin i a * R) x y=if i=x then a*R i y else 0 := by
  rw [pin,Matrix.diagonal_mul]
  split
  · rename_i e;rw [e]
  · rw [zero_mul]

theorem two_det (R : Sq X) (i j : X) (a b : ℝ) :
    tau R (pin i a + pin j b) =
      (1-a*R i i)*(1-b*R j j)-a*b*(R i j*R j i) := by
  let s : Fin 2 → X := ![i,j]
  let w : Fin 2 → ℝ := ![a,b]
  let A : Matrix X (Fin 2) ℝ := fun x k => if s k=x then 1 else 0
  let B : Matrix (Fin 2) X ℝ := fun k y => w k*R (s k) y
  have u : (pin i a + pin j b)*R=A*B := by
    ext x y
    rw [add_mul,Matrix.add_apply,row_pin,row_pin,Matrix.mul_apply]
    simp [A,B,Fin.sum_univ_two,s,w,ite_mul]
  have v (k l : Fin 2) : (B*A) k l=w k*R (s k) (s l) := by
    simp [Matrix.mul_apply,B,A,mul_ite]
  rw [tau,u,exchange,Matrix.det_fin_two]
  simp [Matrix.sub_apply,Matrix.one_apply,v,w,s]
  ring

theorem symm_works {H F R : Sq X} (k : Works H F R) (h : Hᵀ=H) (f : Fᵀ=F) :
    Rᵀ=R := by
  have e : R=H+R*F*H := by
    rw [Works,mul_sub,Matrix.mul_one,←mul_assoc] at k
    exact sub_eq_iff_eq_add.mp k
  have g : Rᵀ=H+H*F*Rᵀ := by
    have v := congrArg Matrix.transpose e
    simpa only [Matrix.transpose_add,Matrix.transpose_mul,h,f,mul_assoc] using v
  have l : R*F*Rᵀ=R*F*H+R*F*(H*F*Rᵀ) := by
    conv_lhs => rw [g,mul_add]
  have r : R*F*Rᵀ=H*F*Rᵀ+R*F*(H*F*Rᵀ) := by
    conv_lhs => lhs; lhs; rw [e]
    simp only [add_mul,mul_assoc]
  exact g.trans ((congrArg (H+·) (add_right_cancel (r.symm.trans l))).trans e.symm)

theorem two_shift {H F R : Sq X} (k : Works H F R) (h : Rᵀ=R)
    (i j : X) (a b : ℝ) :
    shiftTwo H F i j a b = tau H F *
      ((1-a*R i i)*(1-b*R j j)-a*b*(R i j)^2) := by
  have e : R j i=R i j := congrArg (fun M : Sq X => M i j) h
  rw [shiftTwo,update k,two_det,e,sq]

theorem one_shift {H F R : Sq X} (k : Works H F R) (i : X) (a : ℝ) :
    shiftOne H F i a = tau H F * (1-a*R i i) := by
  have z : pin i 0=0 := by ext x y;simp [pin,Matrix.diagonal_apply]
  have l := two_det R i i a 0
  simp only [z,add_zero,zero_mul,mul_zero,sub_zero,mul_one] at l
  rw [shiftOne,update k,l]

def delta (H F : Sq X) (i j : X) :=
  shiftOne H F i 1*shiftOne H F j 1-tau H F*shiftTwo H F i j 1 1

theorem jacobi {H F R : Sq X} (k : Works H F R) (h : Rᵀ=R) (i j : X) :
    delta H F i j=(tau H F*R i j)^2 := by
  rw [delta,one_shift k,one_shift k,two_shift k h]
  ring

theorem recover {H F R : Sq X} (k : Works H F R) (h : Rᵀ=R)
    (p : 0<tau H F) (i j : X) (pos : 0≤R i j) :
    Real.sqrt (delta H F i j)/tau H F=R i j := by
  rw [jacobi k h,Real.sqrt_sq (mul_nonneg p.le pos),mul_div_cancel_left₀ _ p.ne']

#print axioms symm_works
#print axioms one_shift
#print axioms two_shift
#print axioms jacobi
#print axioms recover
end Words158
