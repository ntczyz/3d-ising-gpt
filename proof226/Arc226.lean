import Full226
import Mathlib.Data.ZMod.Basic
set_option autoImplicit false
namespace Infra226
noncomputable section
variable {n : ℕ} [NeZero n]

def arc (p : ZMod (2*n)) (i : Bool×Fin n) :=
  if i.1 then p-(i.2.val:ZMod (2*n)) else p+1+(i.2.val:ZMod (2*n))

theorem small (k : ℕ) (p : 0<k) (q : k<2*n) : (k:ZMod (2*n))≠0 := by
  intro h
  have w := ZMod.val_natCast_of_lt q
  rw [h,ZMod.val_zero] at w
  omega

theorem arcInjective (p : ZMod (2*n)) : Function.Injective (arc p) := by
  have y (i j : Fin n) : p-(i.val:ZMod (2*n))≠p+1+(j.val:ZMod (2*n)) := by
    intro h
    apply small (n:=n) (i.val+j.val+1) (by omega) (by omega)
    push_cast
    linear_combination -h
  have t (i j : Fin n) (h : (i.val:ZMod (2*n))=j.val) : i=j := by
    apply Fin.ext
    have g := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (show i.val<2*n by omega),
      ZMod.val_natCast_of_lt (show j.val<2*n by omega)] at g
  rintro ⟨b,i⟩ ⟨c,j⟩ h
  cases b <;> cases c <;> simp only [arc,Bool.false_eq_true,if_false,if_true] at h
  · rw [t i j (add_left_cancel h)]
  · exact False.elim (y j i h.symm)
  · exact False.elim (y i j h)
  · rw [t i j (sub_right_inj.mp h)]

def cycleRef (p : ZMod (2*n)) : Bool×Fin n≃ZMod (2*n) :=
  Equiv.ofBijective (arc p) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨arcInjective p,by rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,ZMod.card]⟩)

theorem crossLeft (p : ZMod (2*n)) (i j : Fin n) (h : i≠j) :
    arc p (false,j)≠arc p (true,i)+1 ∧ arc p (true,i)≠arc p (false,j)+1 := by
  have a : i.val≠j.val := fun w=>h (Fin.ext w)
  simp only [arc,Bool.false_eq_true,if_false,if_true]
  constructor
  · intro c
    apply small (n:=n) (i.val+j.val) (by omega) (by omega)
    push_cast
    linear_combination c
  · intro c
    apply small (n:=n) (i.val+j.val+2) (by omega) (by omega)
    push_cast
    linear_combination -c

#print axioms arcInjective
#print axioms crossLeft
end
end Infra226
