import Defect189

/-! The signed directed-edge kernel for a planar layer. For unequal
bond weights the skew matrix is J(1-T^2)K, not generally JK. -/
namespace Skew189
open Matrix

def back (d : Fin 4) : Fin 4 := ⟨(d.val+2)%4, Nat.mod_lt _ (by decide)⟩
def sign (d : Fin 4) : ℤ := if d.val < 2 then 1 else -1
def turn (d f : Fin 4) : ℤ :=
  if f = back d then 0
  else if (d=0 ∧ f=3) ∨ (d=3 ∧ f=0) then -1 else 1

theorem orientation : ∀ d f : Fin 4,
    turn (back f) (back d)*sign (back f) = sign (back d)*turn d f := by
  decide

section
variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
variable {B J T L : Matrix I I R}

def W (T : Matrix I I R) := 1-T*T
def kernel (T L : Matrix I I R) := T-L*W T

theorem solve (eq : (1-B*T)*L=B) : (1-B*T)*kernel T L = T-B := by
  rw [kernel,mul_sub,←mul_assoc (1-B*T) L,eq,sub_mul,one_mul,W,mul_sub,mul_one,mul_assoc]
  abel

theorem symmetry (eq : (1-B*T)*L=B) (b : Bᵀ*J=J*B) (t : Tᵀ*J=J*T) :
    Lᵀ*J=J*L := by
  have res : (1-B*T)ᵀ*J=J*(1-T*B) := by
    rw [transpose_sub,transpose_one,transpose_mul,sub_mul,one_mul,
        mul_assoc,b,←mul_assoc,t,mul_sub,mul_one,mul_assoc]
  have product : Lᵀ*J*(1-T*B)=J*B := by
    rw [mul_assoc,←res,←mul_assoc,←transpose_mul,eq,b]
  have inv : (1-T*B)*(1+T*L)=1 := by
    have p : L-B*T*L=B := by simpa only [sub_mul,one_mul] using eq
    rw [mul_add,mul_one,sub_mul,one_mul,mul_assoc T B,
        ←mul_assoc B T L,←mul_sub T L,p]
    abel
  have flip : B*(1+T*L)=L := by
    rw [sub_mul,one_mul] at eq
    rw [mul_add,mul_one,←mul_assoc]
    exact (sub_eq_iff_eq_add.mp eq).symm
  calc
    _ = Lᵀ*J*((1-T*B)*(1+T*L)) := by rw [inv,mul_one]
    _ = _ := by rw [←mul_assoc,product,mul_assoc,flip]

theorem weight (t : Tᵀ*J=J*T) : (W T)ᵀ*J=J*(W T) := by
  rw [W,transpose_sub,transpose_one,transpose_mul,sub_mul,one_mul,
      mul_assoc,t,←mul_assoc,t,mul_sub,mul_one,mul_assoc]

theorem skew (eq : (1-B*T)*L=B) (b : Bᵀ*J=J*B)
    (t : Tᵀ*J=J*T) (j : Jᵀ= -J) :
    (J*W T*kernel T L)ᵀ= -(J*W T*kernel T L) := by
  have w := weight t
  have s := symmetry eq b t
  have c : T*W T=W T*T := by rw [W,mul_sub,mul_one,sub_mul,one_mul,mul_assoc]
  rw [transpose_mul,transpose_mul,j,mul_neg,w,mul_neg,neg_inj,
      kernel,transpose_sub,transpose_mul,sub_mul,mul_sub,
      ←mul_assoc Tᵀ J,t,mul_assoc J T,c,
      ←mul_assoc _ J (W T),mul_assoc _ Lᵀ J,s,←mul_assoc _ J L,w]
  simp only [mul_assoc]

#print axioms orientation
#print axioms solve
#print axioms symmetry
#print axioms weight
#print axioms skew
end
end Skew189
