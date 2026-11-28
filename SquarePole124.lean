import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace SquarePole124

-- Row-major labels: 0--1 and 2--3 horizontal; the other two bonds vertical.
def boundary (e : Nat) : Nat :=
  (if e.testBit 0 then 3 else 0) ^^^ (if e.testBit 1 then 12 else 0) ^^^
  (if e.testBit 2 then 5 else 0) ^^^ (if e.testBit 3 then 10 else 0)

def degree (e : Nat) := ((e.testBit 0).toNat+(e.testBit 1).toNat,
  (e.testBit 2).toNat+(e.testBit 3).toNat)

def terms (s : Nat) := (((List.range 16).filter fun e => boundary e == s).map degree)
def pairs := [3,12,5,10,6,9]
theorem actual_edge_counts :
    terms 0=[(0,0),(2,2)] ∧ terms 15=[(2,0),(0,2)] ∧
    terms 3=[(1,0),(1,2)] ∧ terms 5=[(0,1),(2,1)] ∧ terms 6=[(1,1),(1,1)] ∧
    pairs.all (fun s => terms s == terms (15 ^^^ s) || terms s == (terms (15 ^^^ s)).reverse) = true := by native_decide

-- Rank-one lifting on the physical even block: vacuum, pair, and four-source.
theorem blocks (w b g k G : ℝ) :
    w^2*b = 1*w^2-w^2*(1-b) ∧
    w^2*G=(w*g)*(w*k)+w^2*(G-g*k) ∧
    w^3*g=(w*g)*w^2 ∧ w^4=(w^2)^2 := by
  constructor <;> [ring; constructor <;> [ring; constructor <;> ring]]

theorem endpoints (u v h y : ℝ) (hy : y^2-h^2 ≠ 0) :
    u*((y*u-h*v)/(y^2-h^2))+v*((y*v-h*u)/(y^2-h^2)) =
    (y*(u^2+v^2)-2*h*u*v)/(y^2-h^2) := by field_simp; ring

theorem temp_weight (w : ℝ) (hw : w≠0) :
    (1/w)^2+w^2=w^2+1/w^2 ∧ (1/w)*w=1 := by
  constructor
  · field_simp; ring
  · simp [hw]

theorem temp_order (x y : ℝ) (hx : 0<x) (hxy : x<y) (hy : y<1) :
    y+1/y < x+1/x := by
  have pos : 0 < (y-x)*(1-x*y) := mul_pos (sub_pos.mpr hxy)
    (sub_pos.mpr (by nlinarith [mul_pos hx (sub_pos.mpr hy)]))
  have eqn : (x+1/x)-(y+1/y)=(y-x)*(1-x*y)/(x*y) := by
    field_simp [hx.ne', (hx.trans hxy).ne']; ring
  exact sub_pos.mp (eqn.symm ▸ div_pos pos (mul_pos hx (hx.trans hxy)))
theorem secular_clear (y h k den num : ℝ) (hd : den≠0) (hy : y^2-h^2≠0) :
    (1=num/den+(y*k-2*h)/(y^2-h^2)) ↔
    (y^2-h^2-y*k+2*h)*den-(y^2-h^2)*num=0 := by
  constructor
  · intro eqn
    field_simp [hd,hy] at eqn
    nlinarith only [eqn]
  · intro eqn
    field_simp [hd,hy]
    nlinarith only [eqn]
end SquarePole124



