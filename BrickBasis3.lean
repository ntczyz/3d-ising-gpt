import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace BrickBasis3
-- Directions x,y,z have four edges each; corner bits index x+2y+4z.
def mask (is : List Nat) := is.foldl (fun s i => s+2^i) 0
def edge : List Nat := [[0,1,4,5],[2,3,6,7],[0,2,8,9],[1,3,10,11]].map mask
def corner : List Nat := [[0,1,2,3],[4,5,6,7],[0,1,4,5],[2,3,6,7]].map mask
def combine (fs : List Nat) (s : Nat) :=
  ((List.range 4).filter s.testBit).foldl (fun r i => r ^^^ fs[i]!) 0
def lengthE (s : Nat) := ((List.range 12).filter (combine edge s).testBit).length
def reps : List Nat := [0,1,2,4,8,5,9,3]
theorem brick_check :
    ((List.range 16).filter (fun s => combine corner s == 0)) = [0,15] ∧
    (reps.map (combine corner)).Nodup ∧
    reps.map lengthE = [0,4,4,4,4,6,6,8] ∧
    (reps.all (fun s => (List.range 16).all (fun u =>
        combine corner u != combine corner s || decide (lengthE s ≤ lengthE u)))) = true := by decide

theorem brick_gain (c : ℝ) :
    (1+4*c^4+2*c^6+c^8)-(1+c^4)^3 =
    c^4*(1-c^2)*(1+3*c^2+c^4+c^6) := by ring
theorem strict_gain (c : ℝ) (hc : 0<c) (hl : c<1) :
    (1+c^4)^3 < 1+4*c^4+2*c^6+c^8 := by
  apply sub_pos.mp
  rw [brick_gain]
  have h : 0<1-c^2 := by nlinarith [mul_pos (sub_pos.mpr hl) (show 0<1+c by linarith)]
  positivity
end BrickBasis3
