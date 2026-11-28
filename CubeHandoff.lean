import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

namespace CubeHandoff
noncomputable def avg (f : ℝ → ℝ) := (f 1+f (-1))/2
-- The two-port weight of a zero-field spin-flip-symmetric cube has this form.
theorem four_corner_loop (u v : ℝ) :
    (avg fun a => avg fun b => avg fun c => avg fun d =>
      (u+v*a*b)*(u+v*b*c)*(u+v*c*d)*(u+v*d*a)) = u^4+v^4 := by
  unfold avg
  ring

def edges := (List.range 8).bind fun i =>
  (([1,2,4] : List Nat).filter (fun d => (i &&& d)==0)).map fun d =>
    2^i+2^(i+d)
def table : Array (Array Nat) := Id.run do
  let mut terms := #[(0,0)]
  for e in edges do
    let old := terms
    for (s,k) in old do terms := terms.push (s ^^^ e,k+1)
  let mut hist := Array.mkArray 256 (Array.mkArray 13 0)
  for (s,k) in terms do
    let row := hist[s]!
    hist := hist.set! s (row.set! k (row[k]!+1))
  return hist
theorem cube_polynomials :
    table[0]! = #[1,0,0,0,6,0,16,0,9,0,0,0,0] ∧
    table[3]! = #[0,1,0,2,0,12,0,14,0,3,0,0,0] := by native_decide

abbrev P := ℤ × ℤ × ℤ
def residues (x y z : ℤ) : P := (x%4,y%4,z%2)
def fourBases (x y z : ℤ) : List P :=
  [residues x (y-1) z,residues x (y+1) z,residues (x-1) y (z-1),residues (x+1) y (z-1)]
def packed := fourBases 0 1 0 ++ fourBases 2 3 0
theorem period_cover : ∀ x y : Fin 4, ∀ z : Fin 2,
    packed.count ((x:ℤ),(y:ℤ),(z:ℤ)) =
      if x.val%2=y.val%2 ∧ x.val%2=z.val%2 then 1 else 0 := by decide
#print axioms cube_polynomials
end CubeHandoff
