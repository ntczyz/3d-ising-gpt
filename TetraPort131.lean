import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace TetraPort131
open scoped BigOperators Matrix
open Matrix
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
noncomputable section
abbrev V := Bool × Bool × Bool
def evenCorner : Fin 4 → V :=
  ![(false,false,false),(false,true,true),(true,false,true),(true,true,false)]
def opp (x : V) : V := (!x.1,!x.2.1,!x.2.2)
def adjacent (p q : V) : Bool := decide ((xor p.1 q.1).toNat+
  (xor p.2.1 q.2.1).toNat+(xor p.2.2 q.2.2).toNat=1)
def allCorners (s : Bool × Fin 4) := if s.1 then opp (evenCorner s.2) else evenCorner s.2

theorem vertices : Function.Bijective allCorners := by decide
theorem cube_edges : ∀ p q : Bool × Fin 4,
    adjacent (allCorners p) (allCorners q)=decide (p.1≠q.1 ∧ p.2≠q.2) := by decide

variable {F : Type} [CommRing F]
def edge (w : F) (a b : Bool) : F := if a=b then 1 else w
def localWeight (w : F) (s : Fin 4 → Bool) (i : Fin 4) (h : Bool) :=
  ∏ j ∈ Finset.univ.erase i, edge w h (s j)
def cube (w : F) (s : Fin 4 → Bool) : F :=
  ∑ h : Fin 4 → Bool, ∏ i,localWeight w s i (h i)
theorem eliminate (w : F) (s : Fin 4 → Bool) :
    cube w s=∏ i,∑ b : Bool,localWeight w s i b := by
  classical
  have h := Finset.sum_prod_piFinset (ι:=Fin 4) Finset.univ (fun i b => localWeight w s i b)
  rw [Fintype.piFinset_univ] at h
  exact h

def star (w : F) (a b c : Bool) := edge w false a * edge w false b * edge w false c+
  edge w true a * edge w true b * edge w true c
theorem star_value (w : F) (a b c : Bool) :
    star w a b c=if a=b ∧ b=c then 1+w^3 else w+w^2 := by
  cases a <;> cases b <;> cases c <;> simp [star,edge] <;> ring

theorem stars (w : F) (a b c d : Bool) :
    cube w ![a,b,c,d]=star w b c d * star w a c d * star w a b d * star w a b c := by
  have e0 : (Finset.univ.erase 0 : Finset (Fin 4))={1,2,3} := by decide
  have e1 : (Finset.univ.erase 1 : Finset (Fin 4))={0,2,3} := by decide
  have e2 : (Finset.univ.erase 2 : Finset (Fin 4))={0,1,3} := by decide
  have e3 : (Finset.univ.erase 3 : Finset (Fin 4))={0,1,2} := by decide
  rw [eliminate]
  simp [Fin.prod_univ_four,Fintype.sum_bool,localWeight,star,e0,e1,e2,e3,add_comm,
    mul_assoc]

def weightClass (p q r : F) (n : Nat) := if n=0 ∨ n=4 then p else if n=2 then r else q
def count (s : Fin 4 → Bool) := ∑ i,(s i).toNat
theorem classes (w : F) (s : Fin 4 → Bool) :
    cube w s=weightClass ((1+w^3)^4) ((1+w^3)*(w+w^2)^3) ((w+w^2)^4) (count s) := by
  have h : s=![s 0,s 1,s 2,s 3] := by funext i; fin_cases i <;> rfl
  conv_lhs => rw [h,stars]
  simp only [star_value,count,Fin.sum_univ_four]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> norm_num [weightClass,Bool.toNat] <;> ring

theorem order (w : F) (s : Fin 4 → Bool) (π : Equiv.Perm (Fin 4)) :
    cube w (s ∘ π)=cube w s := by
  rw [classes,classes]
  congr 1
  exact Equiv.sum_comp π (fun i => (s i).toNat)

abbrev Four (F : Type) := Matrix (Fin 4) (Fin 4) F
def pair : Fin 4 → Bool × Bool := ![(false,false),(true,true),(false,true),(true,false)]
def flat (T : (Fin 4 → Bool) → F) : Four F :=
  fun i j => T ![(pair i).1,(pair i).2,(pair j).1,(pair j).2]
def symmetricFlat (p q r : F) : Four F := !![p,r,q,q; r,p,q,q; q,q,r,r; q,q,r,r]
theorem physical_flat (w : F) :
    flat (cube w)=symmetricFlat ((1+w^3)^4) ((1+w^3)*(w+w^2)^3) ((w+w^2)^4) := by
  ext i j
  change cube w _=_
  rw [classes]
  fin_cases i <;> fin_cases j <;> rfl

def parityFlat (a b c d e f g h : F) : Four F :=
  !![a,b,0,0; g,h,0,0; 0,0,c,d; 0,0,e,f]

theorem pf_det (a b c d e f g h : F) :
    (parityFlat a b c d e f g h).det=(a*h-b*g)*(c*f-d*e) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four,Matrix.det_fin_three,parityFlat,Matrix.submatrix,
    Fin.succAbove,Fin.lt_def]
  ring

theorem pf_adj (a b c d e f g h : F) (p : a*h=b*g) (q : c*f=d*e) :
    (parityFlat a b c d e f g h).adjugate=0 := by
  ext i j
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix,Matrix.det_fin_three]
  fin_cases i <;> fin_cases j
  · change (-1:F)^0*((h)*(c)*(f)-(h)*(d)*(e)-(0)*(0)*(f)+(0)*(d)*(0)+(0)*(0)*(e)-(0)*(c)*(0)) = 0
    linear_combination h*q
  · change (-1:F)^1*((b)*(c)*(f)-(b)*(d)*(e)-(0)*(0)*(f)+(0)*(d)*(0)+(0)*(0)*(e)-(0)*(c)*(0)) = 0
    linear_combination -b*q
  · change (-1:F)^2*((b)*(0)*(f)-(b)*(0)*(e)-(0)*(h)*(f)+(0)*(0)*(0)+(0)*(h)*(e)-(0)*(0)*(0)) = 0
    ring
  · change (-1:F)^3*((b)*(0)*(d)-(b)*(0)*(c)-(0)*(h)*(d)+(0)*(0)*(0)+(0)*(h)*(c)-(0)*(0)*(0)) = 0
    ring
  · change (-1:F)^1*((g)*(c)*(f)-(g)*(d)*(e)-(0)*(0)*(f)+(0)*(d)*(0)+(0)*(0)*(e)-(0)*(c)*(0)) = 0
    linear_combination -g*q
  · change (-1:F)^2*((a)*(c)*(f)-(a)*(d)*(e)-(0)*(0)*(f)+(0)*(d)*(0)+(0)*(0)*(e)-(0)*(c)*(0)) = 0
    linear_combination a*q
  · change (-1:F)^3*((a)*(0)*(f)-(a)*(0)*(e)-(0)*(g)*(f)+(0)*(0)*(0)+(0)*(g)*(e)-(0)*(0)*(0)) = 0
    ring
  · change (-1:F)^4*((a)*(0)*(d)-(a)*(0)*(c)-(0)*(g)*(d)+(0)*(0)*(0)+(0)*(g)*(c)-(0)*(0)*(0)) = 0
    ring
  · change (-1:F)^2*((g)*(0)*(f)-(g)*(d)*(0)-(h)*(0)*(f)+(h)*(d)*(0)+(0)*(0)*(0)-(0)*(0)*(0)) = 0
    ring
  · change (-1:F)^3*((a)*(0)*(f)-(a)*(d)*(0)-(b)*(0)*(f)+(b)*(d)*(0)+(0)*(0)*(0)-(0)*(0)*(0)) = 0
    ring
  · change (-1:F)^4*((a)*(h)*(f)-(a)*(0)*(0)-(b)*(g)*(f)+(b)*(0)*(0)+(0)*(g)*(0)-(0)*(h)*(0)) = 0
    linear_combination f*p
  · change (-1:F)^5*((a)*(h)*(d)-(a)*(0)*(0)-(b)*(g)*(d)+(b)*(0)*(0)+(0)*(g)*(0)-(0)*(h)*(0)) = 0
    linear_combination -d*p
  · change (-1:F)^3*((g)*(0)*(e)-(g)*(c)*(0)-(h)*(0)*(e)+(h)*(c)*(0)+(0)*(0)*(0)-(0)*(0)*(0)) = 0
    ring
  · change (-1:F)^4*((a)*(0)*(e)-(a)*(c)*(0)-(b)*(0)*(e)+(b)*(c)*(0)+(0)*(0)*(0)-(0)*(0)*(0)) = 0
    ring
  · change (-1:F)^5*((a)*(h)*(e)-(a)*(0)*(0)-(b)*(g)*(e)+(b)*(0)*(0)+(0)*(g)*(0)-(0)*(h)*(0)) = 0
    linear_combination -e*p
  · change (-1:F)^6*((a)*(h)*(c)-(a)*(0)*(0)-(b)*(g)*(c)+(b)*(0)*(0)+(0)*(g)*(0)-(0)*(h)*(0)) = 0
    linear_combination c*p

theorem repeated (p q r : F) : (symmetricFlat p q r).det=0 := by
  apply Matrix.det_zero_of_row_eq (i:=2) (j:=3) (by decide)
  rfl

theorem minor (A B : F) :
    (symmetricFlat (A^4) (A*B^3) (B^4)).adjugate 3 3 =
      (A^4-B^4)*B^4*(A^2-B^2)^2 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix,Matrix.det_fin_three]
  change (-1:F)^6*((A^4)*(A^4)*(B^4)-(A^4)*(A*B^3)*(A*B^3)-(B^4)*(B^4)*(B^4)+(B^4)*(A*B^3)*(A*B^3)+(A*B^3)*(B^4)*(A*B^3)-(A*B^3)*(A^4)*(A*B^3)) = _
  ring
end
end TetraPort131
