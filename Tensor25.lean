import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

namespace Tensor25

-- First coordinate ends in an unselected face, second in a selected face.
def step (u g : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  (s.1+s.2, g*(u^4*s.1+u^2*s.2))
def total (s : ℝ × ℝ) := s.1+s.2

theorem adjacent (u a b : ℝ) :
    total (step u b (step u a (1,0))) =
      (1+a*u^4)*(1+b*u^4) + a*b*u^6*(1-u^2) := by
  simp [step,total]; ring

theorem defect_pos (u : ℝ) (h : 0<u) (k : u<1) : 0<u^6*(1-u^2) := by
  have := mul_pos (sub_pos.mpr k) (by linarith : 0<1+u)
  exact mul_pos (pow_pos h _) (by nlinarith)

-- Full word weight, including its incoming occupancy.
def path (u : ℝ) : Bool → List ℝ → ℝ
  | _, [] => 1
  | p, g::gs => path u false gs + g*(if p then u^2 else u^4)*path u true gs

theorem scan (u : ℝ) (gs : List ℝ) (s : ℝ × ℝ) :
    total (gs.foldl (fun v g => step u g v) s) =
      s.1*path u false gs + s.2*path u true gs := by
  induction gs generalizing s with
  | nil => simp [total,path]
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [step, path]
    ring

-- Audit the planar cycle-space map on the physical 2-by-3 layer.
-- Node i is the top of column i, i+3 its bottom; edges 0..2 are rungs.
def edges : List (Nat × Nat) := [(0,3),(1,4),(2,5),(0,1),(1,2),(3,4),(4,5)]
def evenMask (s : Nat) := (List.range 6).all fun v =>
  ((List.range 7).filter (fun i => s.testBit i && (edges[i]!.1 == v || edges[i]!.2 == v))).length % 2 == 0
def allowed (s η : Nat) := (List.range 7).all fun i =>
  !(s.testBit i) || (η.testBit edges[i]!.1 == η.testBit edges[i]!.2)
def faceA : Nat := 1+2+8+32
def faceB : Nat := 2+4+16+64
def perim : Nat := faceA ^^^ faceB
theorem masks : (List.range 128).filter evenMask = [0,faceA,faceB,perim] := by native_decide
theorem eligibility : (List.range 64).all (fun η =>
    allowed perim η == (allowed faceA η && allowed faceB η)) := by native_decide
theorem lengths : [faceA,faceB,perim].map
    (fun s => ((List.range 7).filter s.testBit).length) = [4,4,6] := by native_decide

end Tensor25

