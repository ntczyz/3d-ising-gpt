import Words157Quartic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
open Matrix
noncomputable section
namespace Words157

abbrev Four := Matrix (Fin 4) (Fin 4) ℝ

def vertical (u : ℝ) : Four :=
  !![u^2,u,u,1;u,u^2,1,u;u,1,u^2,u;1,u,u,u^2]

def raw (u : ℝ) : Four :=
  diagonal ![u^2,1,1,1] * vertical u * diagonal ![u,1,1,u] * vertical u

def patternFour (u a b c d : ℝ) : Four :=
  !![u^2*a,u^2*b,u^2*b,u^2*c;b,d,c,b;b,c,d,b;c,b,b,a]

theorem raw_eq (u : ℝ) :
    raw u=patternFour u (diagA u) (crossB u) (crossC u) (diagD u) := by
  ext i j
  rw [raw,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    norm_num [patternFour,vertical,diagA,crossB,crossC,diagD] <;> ring

def shift (A : Four) (x : ℝ) : Four := fun i j => (if i=j then x else 0)-A i j

def minor3 (A : Four) (i j k : Fin 4) :=
  A 1 i*A 2 j*A 3 k-A 1 i*A 2 k*A 3 j-A 1 j*A 2 i*A 3 k+
    A 1 j*A 2 k*A 3 i+A 1 k*A 2 i*A 3 j-A 1 k*A 2 j*A 3 i

theorem laplace (A : Four) :
    A.det=A 0 0*minor3 A 1 2 3-A 0 1*minor3 A 0 2 3+
      A 0 2*minor3 A 0 1 3-A 0 3*minor3 A 0 1 2 := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
  change (-1:ℝ)^0*A 0 0*minor3 A 1 2 3+(-1:ℝ)^1*A 0 1*minor3 A 0 2 3+
    (-1:ℝ)^2*A 0 2*minor3 A 0 1 3+(-1:ℝ)^3*A 0 3*minor3 A 0 1 2=_
  ring

def d3 (a b c d e f g h i : ℝ) := a*e*i-a*f*h-b*d*i+b*f*g+c*d*h-c*e*g

theorem pattern_simplify (u a b c d x : ℝ) :
    (shift (patternFour u a b c d) x).det =
      (x-u^2*a)*d3 (x-d) (0-c) (0-b) (0-c) (x-d) (0-b) (0-b) (0-b) (x-a)-
      (0-u^2*b)*d3 (0-b) (0-c) (0-b) (0-b) (x-d) (0-b) (0-c) (0-b) (x-a)+
      (0-u^2*b)*d3 (0-b) (x-d) (0-b) (0-b) (0-c) (0-b) (0-c) (0-b) (x-a)-
      (0-u^2*c)*d3 (0-b) (x-d) (0-c) (0-b) (0-c) (x-d) (0-c) (0-b) (0-b) := by
  rw [laplace]
  rfl

theorem pattern_det (u a b c d x : ℝ) :
    (shift (patternFour u a b c d) x).det =
      (x-(d-c))*((x-u^2*a)*((x-d-c)*(x-a)-2*b^2) +
        2*u^2*b*((-b)*(x-a)-b*c) - u^2*c*(2*b^2+(x-d-c)*c)) := by
  rw [pattern_simplify]
  unfold d3
  ring

theorem raw_det (u x : ℝ) : (shift (raw u) x).det = quartic u x := by
  rw [raw_eq,pattern_det]
  rfl

open Real

theorem raw_binary {a b c d Q : ℝ} (p : 0<Q) (f : ∀ x : ℝ,
    (shift (raw ((exp Q)^8)) x).det =
      (x-exp (a-Q)*unitR ((exp Q)^8))*(x-exp (b-Q)*unitR ((exp Q)^8))*
      (x-exp (c-Q)*unitR ((exp Q)^8))*(x-exp (d-Q)*unitR ((exp Q)^8))) :
    Binary a b c d ↔ residual (exp Q)=0 := by
  apply split_binary p
  intro x
  rw [←raw_det,f]

#print axioms raw_eq
#print axioms raw_det
#print axioms raw_binary
end Words157
