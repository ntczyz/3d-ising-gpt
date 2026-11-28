import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

namespace PartitionDesign2

-- One BCC side step in the x coordinate of a cube base is either -1 or +1.
theorem ports (x dx : ℤ) (h : dx=1 ∨ dx= -1) :
    (x+dx)/2=x/2 ↔ (x%2=0 ∧ dx=1) ∨ (x%2=1 ∧ dx= -1) := by omega

def bonds : List (Nat × Nat) :=
  (List.range 8).bind fun v => ((List.range 3).filter fun i => !(v.testBit i)).map
    fun i => (v,v+2^i)
def walks := bonds.foldl (fun (l : List (Nat × Nat)) e =>
  l ++ l.map (fun (m,k) => (m ^^^ (2^e.1+2^e.2),k+1))) [(0,0)]
def row (mask : Nat) : Array Int :=
  ((List.range 13).map fun k => (walks.count (mask,k) : Int)).toArray
def conv (u v : Array Int) : Array Int := Id.run do
  let mut p := Array.mkArray 25 (0:Int)
  for i in [:13] do
    for j in [:13] do p := p.set! (i+j) (p[i+j]!+u[i]!*v[j]!)
  return p
def defect (a b c d : Nat) : Array Int :=
  let A := 2^a; let B := 2^b; let C := 2^c; let D := 2^d
  let s := conv (row 0) (row (A+B+C+D))
  let p := conv (row (A+B)) (row (C+D))
  let q := conv (row (A+C)) (row (B+D))
  let r := conv (row (A+D)) (row (B+C))
  ((s.zipWith p (·-·)).zipWith q (·+·)).zipWith r (·-·)
theorem face_matchgate : defect 0 2 6 4 = Array.mkArray 25 0 := by native_decide
-- 4 t^6 (1-t^2)^6, including all zero coefficients through degree 24.
theorem diagonal_defect :
    defect 0 3 7 4 = #[0,0,0,0,0,0,4,0,-24,0,60,0,-80,0,60,0,-24,0,4,0,0,0,0,0,0] := by
  native_decide
theorem diagonal_pos (t : ℝ) (ht : 0<t) (ht' : t<1) : 0<4*t^6*(1-t^2)^6 := by
  have h : 0<1-t^2 := by nlinarith [mul_pos (sub_pos.mpr ht') (show 0<1+t by linarith)]
  positivity
end PartitionDesign2
