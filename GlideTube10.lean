import Mathlib.Tactic.Ring

namespace GlideTube10
def key (x y : ℤ) := ((x+y)%4,if (x+y)%8<4 then x%4 else (y+2)%4)
def shift (x y u v : ℤ) : Prop :=
  ∃ a b : ℤ, u=x+4*a+4*b ∧ v=y-4*a+4*b

theorem shift_iff (x y u v : ℤ) : shift x y u v ↔
    (u-x)%4=0 ∧ (u+v-x-y)%8=0 := by
  constructor
  · rintro ⟨a,b,hu,hv⟩
    constructor <;> omega
  · intro h
    exact ⟨(u-x)/4-(u+v-x-y)/8,(u+v-x-y)/8,by omega,by omega⟩

theorem complete_label (x y u v : ℤ) :
    key x y=key u v ↔ shift x y u v ∨ shift (y+2) (x+2) u v := by
  simp only [key,Prod.mk.injEq,shift_iff]
  split <;> split <;> constructor <;> intro h <;> omega

theorem glide_wrap (x y a b : ℤ) :
    8 ≤ |y+2+4*a+4*b-x|+|x+2-4*a+4*b-y|+|4+8*b| := by
  rcases le_total 0 (y+2+4*a+4*b-x) with h₁|h₁ <;>
    rcases le_total 0 (x+2-4*a+4*b-y) with h₂|h₂ <;>
    rcases le_total 0 (4+8*b) with h₃|h₃ <;>
    simp (disch := omega) only [abs_of_nonneg,abs_of_nonpos] <;> omega

theorem translation_wrap (a b : ℤ) (h : a≠0 ∨ b≠0) :
    8 ≤ |4*a+4*b|+|(-4)*a+4*b|+|8*b| := by
  rcases le_total 0 (4*a+4*b) with h₁|h₁ <;>
    rcases le_total 0 ((-4)*a+4*b) with h₂|h₂ <;>
    rcases le_total 0 (8*b) with h₃|h₃ <;>
    simp (disch := omega) only [abs_of_nonneg,abs_of_nonpos] <;> omega
end GlideTube10
