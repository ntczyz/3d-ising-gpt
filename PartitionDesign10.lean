import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace PartitionDesign10
abbrev P := ℤ × ℤ × ℤ
def h (p : P) : P := (p.1+4,p.2.1-4,p.2.2)
def hInv (p : P) : P := (p.1-4,p.2.1+4,p.2.2)
def g (p : P) : P := (p.2.1+2,p.1+2,p.2.2-4)
def layer (p : P) : ℤ := p.1+p.2.1+p.2.2
theorem glide (p : P) : g (h p)=hInv (g p) ∧
    g (g p)=(p.1+4,p.2.1+4,p.2.2-8) ∧ layer (g p)=layer p := by
  rcases p with ⟨x,y,z⟩
  simp only [g,h,hInv,layer,Prod.mk.injEq]
  (repeat' constructor) <;> omega
def label (x y : ℤ) : ℤ × ℤ :=
  ((x+y)%4,if (x+y)%8<4 then x%4 else (y+2)%4)
theorem invariant (x y : ℤ) :
    label (x+4) (y-4)=label x y ∧ label (y+2) (x+2)=label x y := by
  unfold label
  rw [show x+4+(y-4)=x+y by omega,show y+2+(x+2)=x+y+4 by omega]
  split <;> (try split) <;> simp_all only [Prod.mk.injEq] <;>
    (repeat' constructor) <;> omega
theorem sixteen (j r : ℤ) (hj : 0≤j ∧ j<4) (hr : 0≤r ∧ r<4) :
    label r (j-r)=(j,r) := by
  unfold label; split <;> simp_all only [Prod.mk.injEq] <;> omega
-- Representatives' bonds on passing the seam j=3.
theorem seam (r : ℤ) :
    label (r+1) (3-r)=(0,(1-r)%4) ∧ label r (3-r+1)=(0,(2-r)%4) := by
  unfold label; simp (disch := omega) only [if_pos,if_neg,Prod.mk.injEq]; omega
-- Odd words in g have dz=−8a−4, with dx+dy=−dz.
theorem odd_systole (a dx dy : ℤ) (hs : dx+dy=8*a+4) :
    8 ≤ |dx|+|dy|+|8*a+4| := by simp only [abs_eq_max_neg]; omega
theorem even_systole (a b : ℤ) (hn : a≠0 ∨ b≠0) :
    8 ≤ |4*a+4*b|+|4*a-4*b|+|8*a| := by simp only [abs_eq_max_neg]; omega
end PartitionDesign10
