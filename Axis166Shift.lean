import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Ring
open Finset
open scoped BigOperators
namespace Axis166
abbrev B := ZMod 2
abbrev F := ℕ → ℕ → ℕ → B

def X (f : F) : F := fun i j k => f (i+1) j k - f i j k
def Y (f : F) : F := fun i j k => f i (j+1) k - f i j k
def Z (f : F) : F := fun i j k => f i j (k+1) - f i j k

theorem twice (u : B) : u+u=0 := by
  rw [←two_mul,show (2:B)=0 by decide,zero_mul]

theorem twiceF (f : F) : f+f=0 := by
  funext i j k
  exact twice _

theorem negB (u : B) : -u=u := neg_eq_of_add_eq_zero_left (twice _)
theorem negF (f : F) : -f=f := neg_eq_of_add_eq_zero_left (twiceF _)

theorem XY (f : F) : X (Y f)=Y (X f) := by funext i j k; simp only [X,Y]; abel
theorem XZ (f : F) : X (Z f)=Z (X f) := by funext i j k; simp only [X,Z]; abel
theorem YZ (f : F) : Y (Z f)=Z (Y f) := by funext i j k; simp only [Z,Y]; abel

@[simp] theorem xadd (f g : F) : X (f+g)=X f+X g := by funext i j k; simp [X]; abel
@[simp] theorem yadd (f g : F) : Y (f+g)=Y f+Y g := by funext i j k; simp [Y]; abel
@[simp] theorem zadd (f g : F) : Z (f+g)=Z f+Z g := by funext i j k; simp [Z]; abel
@[simp] theorem xzero : X 0=0 := by funext _ _ _; simp [X]
@[simp] theorem yzero : Y 0=0 := by funext _ _ _; simp [Y]
@[simp] theorem zzero : Z 0=0 := by funext _ _ _; simp [Z]

structure Conditions (g u v w : F) : Prop where
  xy : X (Y g)+Y u+X v=0
  xz : X (Z g)+Z u+X w=0
  yz : Y (Z g)+Z v+Y w=0
  xyz : X (Y (Z g))+Y (Z u)+X (Z v)+X (Y w)=0

theorem vanish (a b c d : F) (r : a+b+c=0) (s : a+b+d=0)
    (t : a+c+d=0) (e : a+b+c+d=0) : a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  rw [r,zero_add] at e
  subst d
  rw [add_zero] at s t
  have z : c=0 := by rwa [s,zero_add] at r
  subst c
  rw [add_zero] at t
  subst a
  rw [zero_add] at s
  exact ⟨rfl,s,rfl,rfl⟩

def planar (g : F) := X (Y (Z g))=0

theorem three {g u v w : F} (e : Conditions g u v w) :
    planar g ∧ Y (Z u)=0 ∧ X (Z v)=0 ∧ X (Y w)=0 := by
  apply vanish _ _ _ _ _ _ _ e.xyz
  · simpa only [zadd,←XZ,←YZ,zzero] using congrArg Z e.xy
  · simpa only [yadd,←XY,YZ u,yzero] using congrArg Y e.xz
  · simpa only [xadd,xzero] using congrArg X e.yz
#print axioms three
end Axis166
