import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

namespace TiltedTube8
def key (x y : ℤ) := (x%4,y%4)
theorem complete_label (x y u v : ℤ) : key x y=key u v ↔
    ∃ i j : ℤ, u-x=4*i ∧ v-y=4*j := by
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp only [key] at h₁ h₂
    exact ⟨u/4-x/4,v/4-y/4,by omega,by omega⟩
  · rintro ⟨i,j,hi,hj⟩
    unfold key
    apply Prod.ext <;> simp only <;> omega

theorem shortest (i j : ℤ) (h : i≠0 ∨ j≠0) :
    8≤|4*i|+|4*j|+|4*i+4*j| := by
  rcases le_total 0 (4*i) with h₁|h₁ <;> rcases le_total 0 (4*j) with h₂|h₂ <;>
    rcases le_total 0 (4*i+4*j) with h₃|h₃ <;>
    simp (disch := omega) only [abs_of_nonneg,abs_of_nonpos] <;> omega

theorem minimal_classes (i j : ℤ) (h : |4*i|+|4*j|+|4*i+4*j|=8) :
    (i=1 ∧ j=0) ∨ (i= -1 ∧ j=0) ∨ (i=0 ∧ j=1) ∨ (i=0 ∧ j= -1) ∨
    (i=1 ∧ j= -1) ∨ (i= -1 ∧ j=1) := by
  rcases le_total 0 (4*i) with h₁|h₁ <;> rcases le_total 0 (4*j) with h₂|h₂ <;>
    rcases le_total 0 (4*i+4*j) with h₃|h₃ <;>
    simp (disch := omega) only [abs_of_nonneg,abs_of_nonpos] at h <;> omega

theorem path_counts : 6*Nat.choose 8 4=420 ∧
    2+2*Nat.choose 8 4+4*Nat.choose 8 4*Nat.choose 4 2=1822 := by decide
end TiltedTube8
