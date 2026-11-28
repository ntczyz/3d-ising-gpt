import Sparse57
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
namespace Mixed98
open Sparse57 (Point shift dirs)

-- Each block consists of transverse steps made at one fixed x level.
-- A positive x step separates blocks, so collisions are tested independently.
def simple (ds : List Point) : Bool := Id.run do
  let mut pos : Point := (0,0,0)
  let mut seen := [pos]
  for z in ds do
    pos := shift pos z
    if seen.contains pos then return false
    seen := pos::seen
  return true

def blocks : List Nat → List Point → Bool
  | [], ds => ds.isEmpty
  | k::ks, ds => simple (ds.take k) && blocks ks (ds.drop k)

def ways (sizes : List Nat) : Nat :=
  (((dirs.drop 2).permutations).filter (blocks sizes)).length

theorem word_counts :
    [[4],[1,3],[2,2],[3,1],[2,1,1],[1,2,1],[1,1,2],[1,1,1,1]].map ways =
    [0,8,16,8,16,16,16,24] := by native_decide

def mixed (d : Nat) : Nat :=
  32 * (d+1).choose 2 + 48 * (d+1).choose 3 + 24 * (d+1).choose 4

theorem mixed_first_digit (d : Nat) :
    mixed d % 16 = 8*((d+1).choose 4 % 2) := by
  unfold mixed
  omega

theorem third_distance : mixed 3 = 408 ∧ mixed 3 % 16 = 8 := by decide
theorem fitted_temperature_residual : mixed 1 = 32 ∧ mixed 2 - 2*mixed 1 = 80 := by decide

theorem distance_polynomial (d : Nat) : mixed d = d*(d+1)*(d^2+5*d+10) := by
  cases d with
  | zero => decide
  | succ d =>
    cases d with
    | zero => decide
    | succ d =>
      let n := d+3
      have h2 := Nat.descFactorial_eq_factorial_mul_choose n 2
      have h3 := Nat.descFactorial_eq_factorial_mul_choose n 3
      have h4 := Nat.descFactorial_eq_factorial_mul_choose n 4
      change 32*n.choose 2 + 48*n.choose 3 + 24*n.choose 4 = _
      calc
        _ = 16*n.descFactorial 2 + 8*n.descFactorial 3 + n.descFactorial 4 := by
          rw [h2,h3,h4]
          norm_num [Nat.factorial]
          ring
        _ = _ := by simp [n,Nat.descFactorial]; ring
end Mixed98
