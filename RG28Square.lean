import Mathlib.Tactic.Ring

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
namespace RG28
structure Orbit (R : Type) where
  a : R
  b : R
  c : R
  d : R

def vertical (q : ℝ) (w : Orbit ℝ) : Orbit ℝ :=
  let z := 1+q^4
  let b := q+q^3
  let c := q^2
  ⟨z*w.a+4*b*w.b+4*c*w.c+2*c*w.d,
   b*w.a+(z+6*c)*w.b+2*b*w.c+b*w.d,
   2*c*w.a+4*b*w.b+(z+2*c)*w.c+2*c*w.d,
   2*c*w.a+4*b*w.b+4*c*w.c+z*w.d⟩

def defect (w : Orbit ℝ) := w.a*w.d*w.c^2-w.b^4
def pair (u v : ℝ) : Orbit ℝ := ⟨u^2*v^2,u*v,u,v^2⟩
theorem input (u v : ℝ) : defect (pair u v) = 0 := by unfold defect pair; ring
theorem face (w : Orbit ℝ) (h : ℝ) (hh : h ≠ 0) :
    defect ⟨h*w.a,w.b,w.c,w.d/h⟩ = defect w := by unfold defect; field_simp; ring

def residual (q u v : ℝ) :=
  let e := v^2-1
  (1+q^4)*2*u^2*e +
    (q+q^3)*2*u*v*((u-1)^2+(u+1)^2*e) +
    q^2*((u-1)^2*(u+1)^2+
    e*(v^2*(u^4+2*u^3+2*u^2+2*u+1)+(u^2+1)^2))

def amplitude (q u v : ℝ) :=
  v^2*q*(1-q)^4*(q+1)^4*
  (2*q^2*u*v+q*u^2*v^2+2*q*u+q*v^2+2*u*v)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem factor (q u v : ℝ) :
    defect (vertical q (pair u v)) = -((u-1)^2*amplitude q u v*residual q u v) := by
  unfold defect vertical pair amplitude residual
  dsimp
  ring

theorem strict (q u v : ℝ) (hq : 0<q) (hq' : q<1) (hu : 0<u)
    (hv : 1≤v) (h : u≠1) : defect (vertical q (pair u v)) < 0 := by
  have e : 0≤v^2-1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hv) (show 0≤v+1 by linarith)]
  have delta : 0<(u-1)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  have shifted : 0<1-q := by linarith
  have ar : 0<amplitude q u v := by unfold amplitude; positivity
  have rr : 0<residual q u v := by unfold residual; dsimp; positivity
  rw [factor]
  exact neg_neg_of_pos (mul_pos (mul_pos delta ar) rr)

theorem classify (q u v : ℝ) (hq : 0<q) (hq' : q<1) (hu : 0<u) (hv : 1≤v) :
    defect (vertical q (pair u v)) = 0 ↔ u=1 := by
  constructor
  · intro he
    by_contra hn
    exact (ne_of_lt (strict q u v hq hq' hu hv hn)) he
  · rintro rfl
    simp [factor]

theorem uniform (q : ℝ) :
    defect (vertical q ⟨1,q^2,q^2,q^4⟩) =
    -(q^4*(q-1)^8*(q+1)^12*(q^2+1)^2) := by
  unfold defect vertical
  dsimp
  ring

def bits (n : Nat) := ((List.range 4).filter (fun i => n.testBit i)).length
def orbit (x : Nat) := if bits x == 0 || bits x == 4 then 0 else
  if bits x == 1 || bits x == 3 then 1 else if x == 5 || x == 10 then 3 else 2
def counts (x : Nat) := (List.range 4).map fun j => (List.range 5).map fun k =>
  ((List.range 16).filter fun y => orbit y == j && bits (x ^^^ y) == k).length
theorem geometry : [0,1,3,5].map counts =
  [[[1,0,0,0,1],[0,4,0,4,0],[0,0,4,0,0],[0,0,2,0,0]],
   [[0,1,0,1,0],[1,0,6,0,1],[0,2,0,2,0],[0,1,0,1,0]],
   [[0,0,2,0,0],[0,4,0,4,0],[1,0,2,0,1],[0,0,2,0,0]],
   [[0,0,2,0,0],[0,4,0,4,0],[0,0,4,0,0],[1,0,0,0,1]]] := by native_decide
def same (q v : ℝ) := (1+q^2)*v+2*q
def opposite (q v : ℝ) := 1+q^2+2*q*v
theorem split (q v : ℝ) : vertical q (pair 1 v) =
    ⟨same q v ^ 2, same q v * opposite q v, opposite q v ^ 2, same q v ^ 2⟩ := by
  unfold vertical pair same opposite
  dsimp
  congr 1 <;> ring
theorem retainedDiagonal (q v : ℝ) :
    same q v - opposite q v = (1-q)^2*(v-1) := by unfold same opposite; ring
end RG28


