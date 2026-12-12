import Mathlib.Tactic.Abel
import Mathlib.Data.ZMod.Basic
namespace Diag166
abbrev T (G : Type*) := ℤ → ℤ → ℤ → G
variable {G : Type*} [AddCommGroup G]

structure Invariant (a b c d : T G) : Prop where
  a0 : ∀ x y z,a (x+1) (y+1) (z+1)=a x y z
  bx : ∀ x y z,b (x+1) (y+1) (z+1)=b (x+2) y z
  cy : ∀ x y z,c (x+1) (y+1) (z+1)=c x (y+2) z
  dz : ∀ x y z,d (x+1) (y+1) (z+1)=d x y (z+2)

def row (a b c d : T G) (x y z r : ℤ) :=
  a x y z + b (x+r) y z + c x (y+r) z + d x y (z+r)
def mix (a : T G) (x y z : ℤ) :=
  a (x+1) (y+1) z - a (x+1) y z - a x (y+1) z + a x y z

variable {a b c d : T G}
theorem step (iv : Invariant a b c d) (r : ℤ) (h : ∀ x y z,row a b c d x y z r=0) :
    ∀ x y z,row a b c d x y z (r+2)=0 := by
  intro x y z
  have e := h (x+1) (y+1) (z+1)
  have m (i : ℤ) : i+1+r=i+r+1 := by abel
  rw [row,iv.a0,m x,m y,m z,iv.bx,iv.cy,iv.dz,add_assoc x,add_assoc y,add_assoc z] at e
  exact e

theorem eliminate (iv : Invariant a b c d)
    (f : ∀ x y z,row a b c d x y z 0=0)
    (g : ∀ x y z,row a b c d x y z 1=0) (x y z : ℤ) :
    mix a x y (z+1)=mix a x y z := by
  have j : ∀ x y z,row a b c d x y z 2=0 := step iv 0 f
  have k : ∀ x y z,row a b c d x y z 3=0 := step iv 1 g
  apply sub_eq_zero.mp
  calc
    _ = row a b c d (x+1) (y+1) (z+1) 0
      - row a b c d (x+1) y (z+1) 1 - row a b c d x (y+1) (z+1) 1
      - row a b c d (x+1) (y+1) z 1 + row a b c d (x+1) y z 2
      + row a b c d x (y+1) z 2 + row a b c d x y (z+1) 2
      - row a b c d x y z 3 := by
        simp only [mix,row,add_zero,add_assoc,show (1:ℤ)+1=2 by decide,show (1:ℤ)+2=3 by decide]
        abel
    _ = 0 := by simp only [f,g,j,k,sub_zero,add_zero]

theorem second
    (f : ∀ x y z,row (0:T G) b c d x y z 0=0)
    (g : ∀ x y z,row (0:T G) b c d x y z 1=0)
    (h : ∀ x y z,row (0:T G) b c d x y z 2=0) (x y z : ℤ) :
    b (x+2) y z-b (x+1) (y+1) z-b (x+1) y (z+1)+b x (y+1) (z+1)=0 := by
  calc
    _ = row (0:T G) b c d x y z 2 - row (0:T G) b c d x (y+1) z 1
          - row (0:T G) b c d x y (z+1) 1 + row (0:T G) b c d x (y+1) (z+1) 0 := by
        simp only [row,Pi.zero_apply,add_zero,add_assoc,show (1:ℤ)+1=2 by decide]
        abel
    _ = 0 := by simp only [f,g,h,sub_zero,add_zero]

#print axioms step
#print axioms eliminate
#print axioms second
end Diag166
