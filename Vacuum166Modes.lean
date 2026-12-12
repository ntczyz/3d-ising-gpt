import Vacuum166
open Gate165 Finset Classical
open scoped BigOperators
noncomputable section
namespace Vacuum166

def key (i j : Port) (t : ℝ) (y : State Port) := 1+t*(spin (y i)*spin (y j))
def gx (t : ℝ) (y : State Port) :=
  key 0 1 t y * key 2 3 t y * key 6 7 t y * key 4 5 t y
def gy (t : ℝ) (y : State Port) :=
  key 0 3 t y * key 1 2 t y * key 4 7 t y * key 5 6 t y
def gz (t : ℝ) (y : State Port) :=
  key 0 7 t y * key 1 6 t y * key 2 5 t y * key 3 4 t y

theorem on_cube (t : ℝ) (y : State Port) :
    walsh (cube t) y = gx t y * gy t y * gz t y := by
  simp only [cube,cut,vertical,walsh_bond,walsh_vac,mul_one,gx,gy,gz,key]
  change key 4 7 t y * (key 0 3 t y * (key 6 7 t y * (key 5 6 t y * (key 4 5 t y *
      (key 2 3 t y * (key 1 2 t y * (key 0 1 t y * (key 3 4 t y * (key 2 5 t y *
      (key 1 6 t y * key 0 7 t y)))))))))) = gx t y * gy t y * gz t y
  unfold gx gy gz
  ac_rfl

def fx : State Port := fun i => decide (i=1 ∨ i=2 ∨ i=5 ∨ i=6)
def fy : State Port := fun i => decide (i=2 ∨ i=3 ∨ i=4 ∨ i=5)
def fz : State Port := fun i => decide (i=4 ∨ i=5 ∨ i=6 ∨ i=7)
def all : State Port := fun _ => true

theorem across (a b : Port) (t : ℝ) (y v : State Port) :
    key a b t (xorState y v)=if v a=v b then key a b t y else key a b (-t) y := by
  simp only [key,xorState,spin_xor,mul_mul_mul_comm (spin (y a)) (spin (v a))]
  rw [rel_eq (v a) (v b),rel]
  split <;> ring

theorem alongX (t : ℝ) (y : State Port) :
    gx t (xorState y fx)=gx (-t) y ∧
    gy t (xorState y fx)=gy t y ∧ gz t (xorState y fx)=gz t y := by
  simp only [gx,gy,gz,across]
  simp (config := { decide := true })

theorem alongY (t : ℝ) (y : State Port) :
    gx t (xorState y fy)=gx t y ∧
    gy t (xorState y fy)=gy (-t) y ∧ gz t (xorState y fy)=gz t y := by
  simp only [gx,gy,gz,across]
  simp (config := { decide := true })

theorem alongZ (t : ℝ) (y : State Port) :
    gx t (xorState y fz)=gx t y ∧
    gy t (xorState y fz)=gy t y ∧ gz t (xorState y fz)=gz (-t) y := by
  simp only [gx,gy,gz,across]
  simp (config := { decide := true })

theorem alongAll (t : ℝ) (y : State Port) :
    gx t (xorState y all)=gx t y ∧
    gy t (xorState y all)=gy t y ∧ gz t (xorState y all)=gz t y := by
  simp only [gx,gy,gz,across,all,if_true,and_self]

#print axioms on_cube
#print axioms across
end Vacuum166

