import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
namespace StarPair126
section
variable {R : Type*} [CommRing R]
def moments (x a b : R) : Matrix (Fin 4) (Fin 4) R :=
 !![1, 3*a*x, 3*b*x^2, a*b*x^3;
    x, a*(1+2*x^2), b*(x^3+2*x), a*b*x^2;
    x^2, a*(x^3+2*x), b*(1+2*x^2), a*b*x;
    x^3, 3*a*x^2, 3*b*x, a*b]
theorem real_moments (x w v r : R) (k : Fin 4) :
 2*((moments x (v*w) (w^2) k 0)+(moments x (v*w) (w^2) k 1)*r+
       (moments x (v*w) (w^2) k 2)*r^2+(moments x (v*w) (w^2) k 3)*r^3)=
 (1+v)*(x+w*r)^k.val*(1+x*w*r)^(3-k.val)+
 (1-v)*(x-w*r)^k.val*(1-x*w*r)^(3-k.val) := by
 fin_cases k <;> norm_num [moments] <;> ring

def S (a b t : R) := (1+a)*(1+b)+2*t*(a+b)
def P (a b t : R) := (1-t)*((a+b)*(1+a*b)+3*t*b*(1+a)^2)
def C (a b t : R) := a*b*(1-t)^3
def characteristic (p x a b : R) : Matrix (Fin 4) (Fin 4) R :=
 fun i j => (if i=j then p else 0) - moments x a b i j
def minor3 (A : Matrix (Fin 4) (Fin 4) R) (i j k : Fin 4) :=
 A 1 i*A 2 j*A 3 k-A 1 i*A 2 k*A 3 j-A 1 j*A 2 i*A 3 k+
 A 1 j*A 2 k*A 3 i+A 1 k*A 2 i*A 3 j-A 1 k*A 2 j*A 3 i
theorem four_laplace (A : Matrix (Fin 4) (Fin 4) R) :
 A.det=A 0 0*minor3 A 1 2 3-A 0 1*minor3 A 0 2 3+A 0 2*minor3 A 0 1 3-A 0 3*minor3 A 0 1 2 := by
 rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
 simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
 -- All succAbove indices in these four minors are closed numerals.
 change (-1:R)^0*A 0 0*minor3 A 1 2 3+(-1:R)^1*A 0 1*minor3 A 0 2 3+
   (-1:R)^2*A 0 2*minor3 A 0 1 3+(-1:R)^3*A 0 3*minor3 A 0 1 2=_
 ring
def d3 (a b c d e f g h i : R) := a*e*i-a*f*h-b*d*i+b*f*g+c*d*h-c*e*g
set_option maxHeartbeats 3500000 in
theorem charpoly_value (p x a b : R) :
 (characteristic p x a b).det=(p^2+C a b (x^2))^2-
  S a b (x^2)*p*(p^2+C a b (x^2))+P a b (x^2)*p^2 := by
 refine (four_laplace (characteristic p x a b)).trans ?_
 change (p-(1))*d3 (p-(a*(1+2*x^2))) (0-(b*(x^3+2*x))) (0-(a*b*x^2)) (0-(a*(x^3+2*x))) (p-(b*(1+2*x^2))) (0-(a*b*x)) (0-(3*a*x^2)) (0-(3*b*x)) (p-(a*b))
   -(0-(3*a*x))*d3 (0-(x)) (0-(b*(x^3+2*x))) (0-(a*b*x^2)) (0-(x^2)) (p-(b*(1+2*x^2))) (0-(a*b*x)) (0-(x^3)) (0-(3*b*x)) (p-(a*b))
   +(0-(3*b*x^2))*d3 (0-(x)) (p-(a*(1+2*x^2))) (0-(a*b*x^2)) (0-(x^2)) (0-(a*(x^3+2*x))) (0-(a*b*x)) (0-(x^3)) (0-(3*a*x^2)) (p-(a*b))
   -(0-(a*b*x^3))*d3 (0-(x)) (p-(a*(1+2*x^2))) (0-(b*(x^3+2*x))) (0-(x^2)) (0-(a*(x^3+2*x))) (p-(b*(1+2*x^2))) (0-(x^3)) (0-(3*a*x^2)) (0-(3*b*x)) = _
 unfold d3 C S P
 ring
theorem two_channels (a b t : R) :
 let U:=1+a*b
 let V:=(1+2*t)*(a+b)
 let h1:=3*t*a*(1-b)^2
 let h2:=3*t^2*b*(1+a)^2
 S a b t=U+V ∧ P a b t=U*V-h1-h2 ∧
 (S a b t)^2-4*P a b t=(U-V)^2+4*(h1+h2) := by
 dsimp [S,P]
 constructor
 · ring
 constructor <;> ring
theorem mix_cancel (a b : R) : a*b+b*(-a)=0 ∧ a^2+b^2=b^2+(-a)^2 := by constructor <;> ring
end
section
variable {F : Type*} [Field F]
theorem paired (p x a b : F) (hp : p≠0) (e : (characteristic p x a b).det=0) :
 (p+C a b (x^2)/p)^2-S a b (x^2)*(p+C a b (x^2)/p)+P a b (x^2)=0 := by
 rw [charpoly_value] at e
 rw [show p+C a b (x^2)/p=(p^2+C a b (x^2))/p by field_simp; ring]
 field_simp [hp]
 linear_combination p*e
end
section
variable {R : Type*} [CommRing R]
-- Antisymmetry on the degree-m polynomial representation, for any m.
theorem homogeneous_reflection (m : Nat) (f : R → R → R)
  (hom : ∀ c a b, f (c*a) (c*b)=c^m*f a b) (x a b : R) :
 f ((x*a+b)-x*(a+x*b)) (x*(x*a+b)-(a+x*b))=(1-x^2)^m*f b (-a) := by
 rw [show (x*a+b)-x*(a+x*b)=(1-x^2)*b by ring,show x*(x*a+b)-(a+x*b)=(1-x^2)*(-a) by ring]
 exact hom _ _ _
theorem odd_weights (m j : Nat) (hm : m%2=1) (hj : j≤m) (v w : R) :
 (w^j*v^(j%2))*(w^(m-j)*v^((m-j)%2))=v*w^m := by
 have he : j%2+(m-j)%2=1 := by omega
 calc
  _=(w^j*w^(m-j))*(v^(j%2)*v^((m-j)%2)) := by ring
  _=_ := by rw [←pow_add,←pow_add,he,pow_one,show j+(m-j)=m by omega]; ring
end
section
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
theorem all_odd_intertwiner (K D Q : A) (c t : R)
    (hd : D*Q*D=c • Q) (hk : K*Q*K=t • Q) :
 (K*D)*(Q*D)*(K*D)=(c*t) • (Q*D) := by
 calc
  _=K*(D*Q*D)*K*D := by simp only [mul_assoc]
  _=_ := by simp only [hd,mul_smul_comm,smul_mul_assoc,hk,smul_smul]
end
theorem uniform_witness :
 S (1/4:ℚ) (1/4) (1/4)=29/16 ∧ P (1/4:ℚ) (1/4) (1/4)=633/1024 ∧
 C (1/4:ℚ) (1/4) (1/4)=27/1024 ∧ (29/16:ℚ)^2-4*(633/1024)=13/16 ∧
 (941:ℤ)^2-13*232^2=185769 ∧ (431:ℤ)^2<185769 ∧ (185769:ℤ)<432^2 := by norm_num [S,P,C]
end StarPair126



