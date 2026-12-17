import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
set_option autoImplicit false
namespace Cumulant218

structure Jet (R : Type) where
  val : R
  top : R

variable {R : Type} [CommRing R]

instance : Zero (Jet R) := ⟨⟨0,0⟩⟩
instance : One (Jet R) := ⟨⟨1,0⟩⟩
instance : Neg (Jet R) := ⟨fun x => ⟨-x.val,-x.top⟩⟩
instance : Add (Jet R) := ⟨fun x y => ⟨x.val+y.val,x.top+y.top⟩⟩
instance : Mul (Jet R) := ⟨fun x y => ⟨x.val*y.val,x.val*y.top+x.top*y.val⟩⟩

theorem extJet (a b : Jet R) (h : a.val=b.val) (k:a.top=b.top) : a=b := by
  cases a;cases b;congr

@[simp] theorem val_zero  : (0:Jet R).val=0 := rfl
@[simp] theorem top_zero  : (0:Jet R).top=0 := rfl
@[simp] theorem val_one  : (1:Jet R).val=1 := rfl
@[simp] theorem top_one  : (1:Jet R).top=0 := rfl
@[simp] theorem val_add (x y : Jet R) : (x+y:Jet R).val=x.val+y.val := rfl
@[simp] theorem top_add (x y : Jet R) : (x+y:Jet R).top=x.top+y.top := rfl
@[simp] theorem val_neg (x : Jet R) : (-x:Jet R).val=-x.val := rfl
@[simp] theorem top_neg (x : Jet R) : (-x:Jet R).top=-x.top := rfl
@[simp] theorem val_mul (x y : Jet R) : (x*y:Jet R).val=x.val*y.val := rfl
@[simp] theorem top_mul (x y : Jet R) : (x*y:Jet R).top=x.val*y.top+x.top*y.val := rfl

instance jetRing : CommRing (Jet R) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := by apply extJet <;> simp only [val_add,top_add] <;> ring
  zero_add _ := by apply extJet <;> simp
  add_zero _ := by apply extJet <;> simp
  add_comm _ _ := by apply extJet <;> simp only [val_add,top_add] <;> ring
  left_distrib _ _ _ := by apply extJet <;> simp only [val_mul,top_mul,val_add,top_add] <;> ring
  right_distrib _ _ _ := by apply extJet <;> simp only [val_mul,top_mul,val_add,top_add] <;> ring
  zero_mul _ := by apply extJet <;> simp
  mul_zero _ := by apply extJet <;> simp
  mul_assoc _ _ _ := by apply extJet <;> simp only [val_mul,top_mul] <;> ring
  one_mul _ := by apply extJet <;> simp
  mul_one _ := by apply extJet <;> simp
  add_left_neg _ := by apply extJet <;> simp
  mul_comm _ _ := by apply extJet <;> simp only [val_mul,top_mul] <;> ring

@[simp] theorem val_sub (x y : Jet R) : (x-y:Jet R).val=x.val-y.val := by simp [sub_eq_add_neg]
@[simp] theorem top_sub (x y : Jet R) : (x-y:Jet R).top=x.top-y.top := by simp [sub_eq_add_neg]

theorem lift_unit (a b d : R) (h : d*a=1) :
    (⟨d,-d*d*b⟩ : Jet R) * ⟨a,b⟩=1 := by
  apply extJet
  · exact h
  · change d*b+ -d*d*b*a=0
    linear_combination -d*b*h

#print axioms jetRing
#print axioms lift_unit
end Cumulant218
